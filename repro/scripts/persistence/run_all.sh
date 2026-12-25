#!/bin/bash
# Reproduce the Rule 30 beam-shift-forever investigation ().
set -e
cd "$(dirname "$0")/scripts"
python3 check_engine.py | tee ../data/check_engine.txt
python3 original_certificate.py 7600 30000
python3 certify_shift.py > /dev/null
cat ../data/certify_shift_sample_D7600.txt
python3 region_extent.py 40000 > ../data/region_extent_T40000.txt
python3 explore_white.py 20000 > ../data/explore_white.txt
python3 make_figures.py
ls -la ../images
du -ch ../images/*.png | tail -1
