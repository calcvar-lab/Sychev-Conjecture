/* Visual Paper — two ledgers: where the hypotheses appear, and the Lean status. */
(function () {
  "use strict";
  const { N, esc, KIND, isRemark, isHyp, abbr, sections, secById, hyps, hypRefs, status, STATUS,
    STATUS_TEXT, mark, fileHref, mdCode, refLink, store } = window.VP;
  const $ = (s, r) => (r || document).querySelector(s);
  const one = (n) => KIND[n.kind].one + " " + n.num;

  /* results of each section, in the order of the text */
  function bySection(filter) {
    const out = [];
    sections.forEach((s) => {
      const ids = s.pieces.filter((p) => p.t === "stmt" && filter(N[p.id])).map((p) => p.id);
      if (ids.length) out.push({ s, ids });
    });
    return out;
  }
  const secHead = (s, span) => `<tr class="grp"><th colspan="${span}" scope="colgroup"><a href="#/s/${encodeURIComponent(s.id)}"><span class="hn">${esc(s.num)}</span>${window.VP.text.unlink(s.title)}</a></th></tr>`;

  /* ------------------------------------------------------------ hypotheses */
  let onlyUsing = store.get("hyp.only", true);
  function buildHyp() {
    const v = $("#v-hypotheses");
    const cols = hyps.map((h) => h.id);
    const groups = bySection((n) => !isHyp(n) && (!onlyUsing || hypRefs[n.id].stmt.size + hypRefs[n.id].proof.size > 0));
    const count = Object.fromEntries(cols.map((h) => [h, { s: 0, p: 0 }]));
    let rows = "";
    groups.forEach(({ s, ids }) => {
      rows += secHead(s, cols.length + 1);
      ids.forEach((id) => {
        const n = N[id], h = hypRefs[id];
        rows += `<tr><th scope="row">${refLink(id, esc(abbr(n)))}<span class="hl-nick">${esc(n.nick || "")}</span></th>` + cols.map((c, k) => {
          const a = h.stmt.has(c), b = h.proof.has(c);
          if (a) count[c].s++; else if (b) count[c].p++;
          const t = a ? `${one(n)} refers to ${N[c].short} in its statement${b ? " and in its proof" : ""}` : b ? `${one(n)} refers to ${N[c].short} in its proof` : "";
          return `<td data-c="${k}" class="${a ? "hs" : b ? "hp" : ""}"${t ? ` title="${esc(t)}"` : ""}>${a ? '<span class="g" aria-label="statement">■</span>' : b ? '<span class="g" aria-label="proof">□</span>' : ""}</td>`;
        }).join("") + `</tr>`;
      });
    });
    const head = `<tr><th scope="col" class="hl-c0">Result</th>${hyps.map((h, k) => `<th scope="col" data-c="${k}">${refLink(h.id, esc(h.short))}</th>`).join("")}</tr>`;
    const foot = `<tr><th scope="row">Results referring to it</th>${cols.map((c, k) => `<td data-c="${k}">${count[c].s + count[c].p}</td>`).join("")}</tr>`;
    v.innerHTML = `<div class="ledger">
      <header class="lg-h"><p class="sc lg-k">Ledger</p><h1>Where the hypotheses appear</h1>
      <p>Each row is a numbered result, each column a hypothesis. A filled square means that the statement of the result refers to the hypothesis; an open square, that only its proof does. </p>
      <p class="caveat">The table is read from the explicit references of the text. A reference to a hypothesis may mean that the result assumes it or that its proof uses it. A hypothesis used without being named is not detected.</p></header>
      <dl class="hl-legend">${hyps.map((h) => `<div><dt>${refLink(h.id, esc(h.short))}</dt><dd>${esc(h.nick)}</dd></div>`).join("")}</dl>
      <p class="hl-opt"><label class="ck"><input type="checkbox" id="hl-only"${onlyUsing ? " checked" : ""}> Only the results that refer to a hypothesis</label></p>
      <div class="tscroll"><table class="hl"><thead>${head}</thead><tbody>${rows}</tbody><tfoot>${foot}</tfoot></table></div></div>`;
    $("#hl-only").onchange = (ev) => { onlyUsing = ev.target.checked; store.set("hyp.only", onlyUsing); buildHyp(); };
    const tbl = v.querySelector(".hl");
    tbl.addEventListener("mouseover", (ev) => {
      const c = ev.target.closest("[data-c]");
      tbl.querySelectorAll(".col").forEach((x) => x.classList.remove("col"));
      if (c) tbl.querySelectorAll(`[data-c="${c.dataset.c}"]`).forEach((x) => x.classList.add("col"));
    });
    tbl.addEventListener("mouseleave", () => tbl.querySelectorAll(".col").forEach((x) => x.classList.remove("col")));
  }

  /* ------------------------------------------------------------ Lean */
  function buildLean() {
    const v = $("#v-lean");
    const tracked = Object.values(N).filter((n) => status(n));
    const counts = {};
    tracked.forEach((n) => { counts[status(n)] = (counts[status(n)] || 0) + 1; });
    const summary = STATUS.filter((s) => counts[s]).map((s) => `<li>${mark(s)}<span class="ln-n">${counts[s]}</span> ${esc(STATUS_TEXT[s].replace(/^Proved in Lean/, "proved").replace(/^Not formalized/, "not formalized").replace(/^Definition formalized/, "definitions formalized"))}</li>`).join("");
    const untracked = Object.values(N).filter((n) => !status(n) && !isRemark(n) && !isHyp(n));
    let rows = "";
    bySection((n) => !!status(n)).forEach(({ s, ids }) => {
      rows += secHead(s, 3);
      ids.forEach((id) => {
        const n = N[id], L = n.lean, st = status(n);
        const decls = (L.decls || []).filter((d, i, a) => a.indexOf(d) === i);
        rows += `<tr id="lean-${esc(id)}"><th scope="row">${refLink(id, esc(one(n)))}<span class="hl-nick">${esc(n.nick || "")}</span></th>` +
          `<td class="ln-st">${mark(st)} ${esc(STATUS_TEXT[st])}</td>` +
          `<td>${decls.length ? "" : (L.note ? `<p class="ln-cm">${mdCode(L.note)}</p>` : "—")}${decls.length ? `<details><summary>${decls.slice(0, 2).map((d) => `<code>${esc(d)}</code>`).join(" ")}${decls.length > 2 ? ` <span class="more">and ${decls.length - 2} more</span>` : ""}</summary>` +
          (L.note ? `<p>${mdCode(L.note)}</p>` : "") +
          (decls.length > 2 ? `<p class="decls">${decls.map((d) => `<code>${esc(d)}</code>`).join(" ")}</p>` : "") +
          ((L.locs || []).length ? `<p class="files">${L.locs.map((d) => `<a href="${fileHref(d.file, d.line)}" target="_blank" rel="noopener">lean/${esc(d.file)}:${d.line}</a>`).join(", ")}</p>` : "") +
          `</details>` : ""}</td></tr>`;
      });
    });
    v.innerHTML = `<div class="ledger">
      <header class="lg-h"><p class="sc lg-k">Ledger</p><h1>The Lean 4 formalization</h1>
      <p>${refLink("T-main", "Theorem 2.2")} is proved in Lean as <code>TonelliObstacle.main_theorem</code> (<a href="${fileHref("Project/Main.lean", 37)}" target="_blank" rel="noopener"><code>lean/Project/Main.lean</code></a>), with the same objects, quantifiers, hypotheses (H<sub>1</sub>), (H<sub>2</sub>), (O<sub>f</sub>), (O<sub>g</sub>) and conclusion, and with no hypothesis taken from other papers. ${refLink("C-sychev", "Corollary 2.3")} (Sychev’s conjecture for finite energy solutions) and ${refLink("C-C1", "Corollary 2.4")} are proved as <code>TonelliObstacle.sychev_conjecture</code> and <code>TonelliObstacle.C1_near_contact</code>. Only the axioms <code>propext</code>, <code>Classical.choice</code> and <code>Quot.sound</code> are used.</p>
      <p>Every numbered result of the article is proved in Lean, and its definitions are formalized: the listed declarations prove it in the formal setting of <a href="${fileHref("Project/Statement.lean")}" target="_blank" rel="noopener"><code>lean/Project/Statement.lean</code></a> (admissible functions, energy, solutions, Dini derivates, Tonelli’s partial regularity). The remarks that only comment on the text have no mathematical content and are not formalized; the examples of ${refLink("Remark-on-results", "Remark 2.6")} are proved. The notes record every difference of formulation between the article and Lean. The Lean files <code>Section2.lean</code>, <code>Section3.lean</code> and <code>Section4.lean</code> correspond to Sections 3, 4 and 5 of the article. All declarations use only <code>propext</code>, <code>Classical.choice</code> and <code>Quot.sound</code>, with no <code>sorry</code>.</p></header>
      <ul class="ln-sum">${summary}${untracked.length ? `<li>${mark(null)}<span class="ln-n">${untracked.length}</span> not in the registry</li>` : ""}</ul>
      <div class="tscroll"><table class="ln"><thead><tr><th scope="col">Result</th><th scope="col">Status</th><th scope="col">Declarations, note and files</th></tr></thead><tbody>${rows}</tbody></table></div>
      ${untracked.length ? `<p class="ln-un">Not in the registry: ${untracked.map((n) => refLink(n.id, esc(one(n)))).join(", ")}.</p>` : ""}
      <p class="ln-un">Hypotheses are not tracked individually; (H<sub>1</sub>) and (H<sub>2</sub>) are explicit assumptions of the Lean main theorem (<code>HypH1</code>, <code>HypH2</code>), and (O<sub>f</sub>), (O<sub>g</sub>) appear in its statement as inequalities between Dini derivates.</p></div>`;
  }

  window.VP.ledgers = { buildHyp, buildLean };
})();
