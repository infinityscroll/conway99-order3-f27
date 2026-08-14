#!/bin/sh
set -eu

if [ -x .venv/bin/python ]; then
  python_bin=.venv/bin/python
else
  python_bin=python3
fi

"$python_bin" verification/verify_f27_certificate_bundle.py
