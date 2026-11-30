# Visual Paper : fichiers et génération

## Fichiers publiés

| Chemin | Contenu |
| --- | --- |
| `../index.html` | Page d’entrée |
| `../data.js` | Texte, renvois, bibliographie et statut Lean de l’article, avec les formules pré-rendues par KaTeX. Ce fichier est généré. |
| `../js/`, `../css/` | Code et styles de l’interface |
| `../figures/` | Figures de l’article en PNG, rendues depuis leur code TikZ |
| `../vendor/` | KaTeX 0.16.11, sous licence MIT (voir `THIRD_PARTY_LICENSES`) |
| `../favicon.svg` | Icône |

Le lien PDF de la page pointe vers `../paper/article.pdf`. Les liens Lean pointent vers `lean/` dans le dépôt GitHub.

## Génération

Les scripts de `../build/` régénèrent `data.js` et les figures à partir de la source LaTeX de l’article.

- `build.py` lit `main.tex`, `main.aux` (numéros) et `main.bbl` (bibliographie) dans `paper/`, ou dans le dossier indiqué par la variable `VP_PAPER_DIR`. Il écrit `../data.js`. Les formules sont rendues par `render.js` avec Node.js. La correspondance entre les énoncés et les déclarations Lean figure dans la table `LEAN` du script.
- `figures.py` compile chaque environnement `figure` de `main.tex` avec `pdflatex`, puis convertit le PDF obtenu en PNG avec `pdftoppm`. Il écrit `../figures/`.
- Les fichiers intermédiaires sont placés dans `../build/tmp/`, que Git ignore.

```sh
cd website/build
VP_PAPER_DIR=/chemin/vers/la/source python build.py
VP_PAPER_DIR=/chemin/vers/la/source python figures.py
```

Le `data.js` et les figures livrés proviennent d’une version de `main.tex` plus récente que `src.tex`. Cette version n’est pas dans le dépôt. Elle correspond à `paper/article.pdf` et contient notamment la section 6 « Declarations ». Pour régénérer le site à l’identique, il faut cette source compilée.

## Sources antérieures

Ce dossier conserve le manuscrit `src.tex`, les figures TikZ et SVG de `figs/` et le `data.js` de la version précédente du Visual Paper. Le site actuel ne les utilise pas.
