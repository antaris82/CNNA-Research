#!/bin/bash
# Claude: build of the four registered roots named in host request 30e5c3f0.
export PATH=/home/claude/lean/lean-4.35.0-linux/bin:$PATH LC_ALL=C; cd /home/claude/cl242-host; O=/home/claude/host322/out
date -u +'start %FT%TZ' > $O/prereq.time; rc=0; lake --wfail --no-ansi build Phase3_0261.CL288NativeBinaryPhaseCounter Phase3_0270.Contacts Phase3_0271.UniformGain Phase3_0212.NativeRingCertificate > $O/prereq_build.log 2>&1 || rc=$?
echo "exit=$rc" >> $O/prereq_build.log; date -u +'end %FT%TZ' >> $O/prereq.time
