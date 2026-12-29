#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
export LC_ALL=C.UTF-8 TZ=UTC SOURCE_DATE_EPOCH=1798554600 FORCE_SOURCE_DATE=1 PYTHONDONTWRITEBYTECODE=1
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
(cd manuscript; latexmk -norc -g -pdf -outdir="$out" -pdflatex='pdflatex -no-shell-escape %O %S' -interaction=nonstopmode -halt-on-error Fuller.tex > "$out/build.log" 2>&1)
cmp manuscript/Fuller.pdf "$out/Fuller.pdf"
gs -q -dSAFER -dNOPAUSE -dBATCH -sDEVICE=nullpage "$out/Fuller.pdf"
for f in scripts/check_counts.py scripts/check_local_ranks.py scripts/check_identities.py scripts/check_minimizers.py scripts/check_persistence.py scripts/check_final_identities.py; do echo "=== $f ==="; python3 "$f"; done
echo 'PDF reproduced byte-identically; finite checks passed (not a formal proof certificate).'
