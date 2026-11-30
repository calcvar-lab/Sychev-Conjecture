#!/usr/bin/env python3
"""Render the TikZ figures of paper/main.tex (or $VP_PAPER_DIR/main.tex) as website/figures/<label>.png.

Each figure environment of the article is compiled on its own (standalone class), with the
packages and macros of the article; \\ref, \\eqref and \\cite are replaced by the numbers and
keys of the compiled article (main.aux, main.bbl). build.py places the images at the figure
markers of the text."""
import os
import re
import subprocess
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
SITE = os.path.dirname(HERE)
PAPER = os.environ.get("VP_PAPER_DIR") or os.path.join(os.path.dirname(SITE), "paper")
TMP = os.path.join(HERE, "tmp", "figures")
OUT = os.path.join(SITE, "figures")


def match_brace(s, i):
    depth = 0
    j = i
    while j < len(s):
        c = s[j]
        if c == "\\":
            j += 2
            continue
        if c == "{":
            depth += 1
        elif c == "}":
            depth -= 1
            if depth == 0:
                return j
        j += 1
    raise ValueError("unbalanced brace")


def aux_numbers():
    nums = {}
    for line in open(os.path.join(PAPER, "main.aux"), encoding="utf-8", errors="replace"):
        if not line.startswith("\\newlabel{"):
            continue
        k = line.index("{") + 1
        key = line[k:line.index("}", k)]
        outer = line.index("{", line.index("}", k))
        inner = outer + 1
        try:
            e = match_brace(line, inner)
        except ValueError:
            continue
        nums[key] = line[inner + 1:e]
    return nums


def bib_keys():
    keys = {}
    s = open(os.path.join(PAPER, "main.bbl"), encoding="utf-8").read()
    for m in re.finditer(r"\\bibitem\[([^\]]*)\]\{([^}]*)\}", s):
        keys[m.group(2)] = m.group(1)
    return keys


def main():
    tex = open(os.path.join(PAPER, "main.tex"), encoding="utf-8").read()
    pre = tex.split("\\begin{document}")[0]
    nums, bib = aux_numbers(), bib_keys()
    keep = []
    for line in pre.split("\n"):
        if re.match(r"\\documentclass|\\usepackage(\[[^\]]*\])?\{(hyperref|amsaddr|fullpage|caption|needspace|placeins|float)\}", line):
            continue
        if line.startswith(("\\title", "\\author", "\\address", "\\email", "\\keywords",
                            "\\newtheorem", "\\theoremstyle", "\\numberwithin", "\\renewcommand{\\qed",
                            "\\def\\proofname", "\\flushbottom")):
            continue
        keep.append(line)
    preamble = "\n".join(keep)
    os.makedirs(TMP, exist_ok=True)
    os.makedirs(OUT, exist_ok=True)
    for m in re.finditer(r"\\begin\{figure\}(\[[^\]]*\])?(.*?)\\end\{figure\}", tex, re.S):
        body = m.group(2)
        lab = re.search(r"\\label\{([^}]*)\}", body)
        if not lab:
            continue
        name = re.sub(r"[^A-Za-z0-9]+", "-", lab.group(1))
        c = body.find("\\caption{")
        if c >= 0:
            body = body[:c] + body[match_brace(body, c + len("\\caption")) + 1:]
        body = re.sub(r"\\label\{[^}]*\}|\\centering", "", body)
        body = re.sub(r"\\eqref\{([^}]*)\}", lambda x: "(" + nums.get(x.group(1), "??") + ")", body)
        body = re.sub(r"\\ref\*?\{([^}]*)\}", lambda x: nums.get(x.group(1), "??"), body)
        body = re.sub(r"\\cite\{([^}]*)\}", lambda x: "[" + ", ".join(bib.get(k.strip(), k) for k in x.group(1).split(",")) + "]", body)
        doc = ("\\documentclass[12pt,border=6pt]{standalone}\n" + preamble +
               "\n\\providecommand{\\hyperref}{}\\renewcommand{\\hyperref}[2][]{#2}\n"
               "\\begin{document}\n" + body.strip() + "\n\\end{document}\n")
        f = os.path.join(TMP, name + ".tex")
        open(f, "w", encoding="utf-8").write(doc)
        r = subprocess.run(["pdflatex", "-interaction=nonstopmode", name + ".tex"], cwd=TMP,
                           capture_output=True, text=True, encoding="utf-8", errors="replace")
        pdf = os.path.join(TMP, name + ".pdf")
        if not os.path.exists(pdf):
            print("FAILED", name, file=sys.stderr)
            print(r.stdout[-1500:], file=sys.stderr)
            continue
        subprocess.run(["pdftoppm", "-r", "200", "-png", "-singlefile", pdf,
                        os.path.join(OUT, name)], check=True)
        print("figures/%s.png" % name)


if __name__ == "__main__":
    main()
