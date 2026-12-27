#!/bin/zsh
# Kernel replay of every module of this project, one module per call.
# (Passing all modules in a single call crashed leanchecker 4.36.0 with exit 139.)
cd "$(dirname "$0")"
C=$HOME/.elan/toolchains/leanprover--lean4---v4.36.0/bin/leanchecker
fail=0
for m in Statements.Headline GbmTwin.Plateau GbmTwin.Gaussian GbmTwin.Brownian GbmTwin.Product \
         GbmTwin.Twin GbmTwin.Laws GbmTwin.Lengths GbmTwin.NotMartingale GbmTwin.Main; do
  nice -n 15 lake env $C $m; r=$?
  echo "$m exit=$r"; [ $r -eq 0 ] || fail=1
done
exit $fail
