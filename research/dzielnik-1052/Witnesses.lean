import Mathlib

/- Research draft: NOT compiled. Modular witnesses checked by exact integer arithmetic.
   First two divisors are listed in OEIS A273949 (Arkadiusz Wesolowski, 2016).
   Last two were independently found by bounded modular search; historical novelty is not claimed.
   AmfixXx application to the mod-3 hypothesis in Erdős 1052. -/
namespace AmfixXx.Dzielnik1052

set_option maxRecDepth 100000 in
theorem witness_16_0 : (149300051969 : ℕ) ∣ 11 ^ 65536 + 1 := by
  have h0 : (11 : ℕ) ^ 1 % 149300051969 = 11 := by decide +kernel
  have h1 : (11 : ℕ) ^ 2 % 149300051969 = 121 := by
    rw [show (2 : ℕ) = 1 * 2 by decide, pow_mul, Nat.pow_mod, h0] <;> decide +kernel
  have h2 : (11 : ℕ) ^ 4 % 149300051969 = 14641 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Nat.pow_mod, h1] <;> decide +kernel
  have h3 : (11 : ℕ) ^ 8 % 149300051969 = 214358881 := by
    rw [show (8 : ℕ) = 4 * 2 by decide, pow_mul, Nat.pow_mod, h2] <;> decide +kernel
  have h4 : (11 : ℕ) ^ 16 % 149300051969 = 100769228938 := by
    rw [show (16 : ℕ) = 8 * 2 by decide, pow_mul, Nat.pow_mod, h3] <;> decide +kernel
  have h5 : (11 : ℕ) ^ 32 % 149300051969 = 4064731694 := by
    rw [show (32 : ℕ) = 16 * 2 by decide, pow_mul, Nat.pow_mod, h4] <;> decide +kernel
  have h6 : (11 : ℕ) ^ 64 % 149300051969 = 136744577424 := by
    rw [show (64 : ℕ) = 32 * 2 by decide, pow_mul, Nat.pow_mod, h5] <;> decide +kernel
  have h7 : (11 : ℕ) ^ 128 % 149300051969 = 122158774545 := by
    rw [show (128 : ℕ) = 64 * 2 by decide, pow_mul, Nat.pow_mod, h6] <;> decide +kernel
  have h8 : (11 : ℕ) ^ 256 % 149300051969 = 35821519492 := by
    rw [show (256 : ℕ) = 128 * 2 by decide, pow_mul, Nat.pow_mod, h7] <;> decide +kernel
  have h9 : (11 : ℕ) ^ 512 % 149300051969 = 30520798164 := by
    rw [show (512 : ℕ) = 256 * 2 by decide, pow_mul, Nat.pow_mod, h8] <;> decide +kernel
  have h10 : (11 : ℕ) ^ 1024 % 149300051969 = 59470225766 := by
    rw [show (1024 : ℕ) = 512 * 2 by decide, pow_mul, Nat.pow_mod, h9] <;> decide +kernel
  have h11 : (11 : ℕ) ^ 2048 % 149300051969 = 98364571917 := by
    rw [show (2048 : ℕ) = 1024 * 2 by decide, pow_mul, Nat.pow_mod, h10] <;> decide +kernel
  have h12 : (11 : ℕ) ^ 4096 % 149300051969 = 123202399526 := by
    rw [show (4096 : ℕ) = 2048 * 2 by decide, pow_mul, Nat.pow_mod, h11] <;> decide +kernel
  have h13 : (11 : ℕ) ^ 8192 % 149300051969 = 23589677503 := by
    rw [show (8192 : ℕ) = 4096 * 2 by decide, pow_mul, Nat.pow_mod, h12] <;> decide +kernel
  have h14 : (11 : ℕ) ^ 16384 % 149300051969 = 11884986423 := by
    rw [show (16384 : ℕ) = 8192 * 2 by decide, pow_mul, Nat.pow_mod, h13] <;> decide +kernel
  have h15 : (11 : ℕ) ^ 32768 % 149300051969 = 83780612473 := by
    rw [show (32768 : ℕ) = 16384 * 2 by decide, pow_mul, Nat.pow_mod, h14] <;> decide +kernel
  have h16 : (11 : ℕ) ^ 65536 % 149300051969 = 149300051968 := by
    rw [show (65536 : ℕ) = 32768 * 2 by decide, pow_mul, Nat.pow_mod, h15] <;> decide +kernel
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, h16] <;> decide +kernel

theorem witness_16_0_mod3 : (149300051969 : ℕ) % 3 = 2 := by decide +kernel
theorem witness_16_0_odd : (149300051969 : ℕ) % 2 = 1 := by decide +kernel
#print axioms witness_16_0

set_option maxRecDepth 100000 in
theorem witness_31_1 : (184683593729 : ℕ) ∣ 11 ^ 2147483648 + 1 := by
  have h0 : (11 : ℕ) ^ 1 % 184683593729 = 11 := by decide +kernel
  have h1 : (11 : ℕ) ^ 2 % 184683593729 = 121 := by
    rw [show (2 : ℕ) = 1 * 2 by decide, pow_mul, Nat.pow_mod, h0] <;> decide +kernel
  have h2 : (11 : ℕ) ^ 4 % 184683593729 = 14641 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Nat.pow_mod, h1] <;> decide +kernel
  have h3 : (11 : ℕ) ^ 8 % 184683593729 = 214358881 := by
    rw [show (8 : ℕ) = 4 * 2 by decide, pow_mul, Nat.pow_mod, h2] <;> decide +kernel
  have h4 : (11 : ℕ) ^ 16 % 184683593729 = 82376609503 := by
    rw [show (16 : ℕ) = 8 * 2 by decide, pow_mul, Nat.pow_mod, h3] <;> decide +kernel
  have h5 : (11 : ℕ) ^ 32 % 184683593729 = 137412387908 := by
    rw [show (32 : ℕ) = 16 * 2 by decide, pow_mul, Nat.pow_mod, h4] <;> decide +kernel
  have h6 : (11 : ℕ) ^ 64 % 184683593729 = 122737079451 := by
    rw [show (64 : ℕ) = 32 * 2 by decide, pow_mul, Nat.pow_mod, h5] <;> decide +kernel
  have h7 : (11 : ℕ) ^ 128 % 184683593729 = 105758495374 := by
    rw [show (128 : ℕ) = 64 * 2 by decide, pow_mul, Nat.pow_mod, h6] <;> decide +kernel
  have h8 : (11 : ℕ) ^ 256 % 184683593729 = 152128666659 := by
    rw [show (256 : ℕ) = 128 * 2 by decide, pow_mul, Nat.pow_mod, h7] <;> decide +kernel
  have h9 : (11 : ℕ) ^ 512 % 184683593729 = 142591658100 := by
    rw [show (512 : ℕ) = 256 * 2 by decide, pow_mul, Nat.pow_mod, h8] <;> decide +kernel
  have h10 : (11 : ℕ) ^ 1024 % 184683593729 = 71726318134 := by
    rw [show (1024 : ℕ) = 512 * 2 by decide, pow_mul, Nat.pow_mod, h9] <;> decide +kernel
  have h11 : (11 : ℕ) ^ 2048 % 184683593729 = 92653438065 := by
    rw [show (2048 : ℕ) = 1024 * 2 by decide, pow_mul, Nat.pow_mod, h10] <;> decide +kernel
  have h12 : (11 : ℕ) ^ 4096 % 184683593729 = 76193132351 := by
    rw [show (4096 : ℕ) = 2048 * 2 by decide, pow_mul, Nat.pow_mod, h11] <;> decide +kernel
  have h13 : (11 : ℕ) ^ 8192 % 184683593729 = 52110677908 := by
    rw [show (8192 : ℕ) = 4096 * 2 by decide, pow_mul, Nat.pow_mod, h12] <;> decide +kernel
  have h14 : (11 : ℕ) ^ 16384 % 184683593729 = 114916199518 := by
    rw [show (16384 : ℕ) = 8192 * 2 by decide, pow_mul, Nat.pow_mod, h13] <;> decide +kernel
  have h15 : (11 : ℕ) ^ 32768 % 184683593729 = 152134668051 := by
    rw [show (32768 : ℕ) = 16384 * 2 by decide, pow_mul, Nat.pow_mod, h14] <;> decide +kernel
  have h16 : (11 : ℕ) ^ 65536 % 184683593729 = 57496205620 := by
    rw [show (65536 : ℕ) = 32768 * 2 by decide, pow_mul, Nat.pow_mod, h15] <;> decide +kernel
  have h17 : (11 : ℕ) ^ 131072 % 184683593729 = 89095913215 := by
    rw [show (131072 : ℕ) = 65536 * 2 by decide, pow_mul, Nat.pow_mod, h16] <;> decide +kernel
  have h18 : (11 : ℕ) ^ 262144 % 184683593729 = 36532603064 := by
    rw [show (262144 : ℕ) = 131072 * 2 by decide, pow_mul, Nat.pow_mod, h17] <;> decide +kernel
  have h19 : (11 : ℕ) ^ 524288 % 184683593729 = 142845092178 := by
    rw [show (524288 : ℕ) = 262144 * 2 by decide, pow_mul, Nat.pow_mod, h18] <;> decide +kernel
  have h20 : (11 : ℕ) ^ 1048576 % 184683593729 = 102789465705 := by
    rw [show (1048576 : ℕ) = 524288 * 2 by decide, pow_mul, Nat.pow_mod, h19] <;> decide +kernel
  have h21 : (11 : ℕ) ^ 2097152 % 184683593729 = 33628185766 := by
    rw [show (2097152 : ℕ) = 1048576 * 2 by decide, pow_mul, Nat.pow_mod, h20] <;> decide +kernel
  have h22 : (11 : ℕ) ^ 4194304 % 184683593729 = 4657084253 := by
    rw [show (4194304 : ℕ) = 2097152 * 2 by decide, pow_mul, Nat.pow_mod, h21] <;> decide +kernel
  have h23 : (11 : ℕ) ^ 8388608 % 184683593729 = 113362184926 := by
    rw [show (8388608 : ℕ) = 4194304 * 2 by decide, pow_mul, Nat.pow_mod, h22] <;> decide +kernel
  have h24 : (11 : ℕ) ^ 16777216 % 184683593729 = 71783623885 := by
    rw [show (16777216 : ℕ) = 8388608 * 2 by decide, pow_mul, Nat.pow_mod, h23] <;> decide +kernel
  have h25 : (11 : ℕ) ^ 33554432 % 184683593729 = 180688192570 := by
    rw [show (33554432 : ℕ) = 16777216 * 2 by decide, pow_mul, Nat.pow_mod, h24] <;> decide +kernel
  have h26 : (11 : ℕ) ^ 67108864 % 184683593729 = 20509158854 := by
    rw [show (67108864 : ℕ) = 33554432 * 2 by decide, pow_mul, Nat.pow_mod, h25] <;> decide +kernel
  have h27 : (11 : ℕ) ^ 134217728 % 184683593729 = 101642115199 := by
    rw [show (134217728 : ℕ) = 67108864 * 2 by decide, pow_mul, Nat.pow_mod, h26] <;> decide +kernel
  have h28 : (11 : ℕ) ^ 268435456 % 184683593729 = 67224670172 := by
    rw [show (268435456 : ℕ) = 134217728 * 2 by decide, pow_mul, Nat.pow_mod, h27] <;> decide +kernel
  have h29 : (11 : ℕ) ^ 536870912 % 184683593729 = 116995993534 := by
    rw [show (536870912 : ℕ) = 268435456 * 2 by decide, pow_mul, Nat.pow_mod, h28] <;> decide +kernel
  have h30 : (11 : ℕ) ^ 1073741824 % 184683593729 = 53430616396 := by
    rw [show (1073741824 : ℕ) = 536870912 * 2 by decide, pow_mul, Nat.pow_mod, h29] <;> decide +kernel
  have h31 : (11 : ℕ) ^ 2147483648 % 184683593729 = 184683593728 := by
    rw [show (2147483648 : ℕ) = 1073741824 * 2 by decide, pow_mul, Nat.pow_mod, h30] <;> decide +kernel
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, h31] <;> decide +kernel

theorem witness_31_1_mod3 : (184683593729 : ℕ) % 3 = 2 := by decide +kernel
theorem witness_31_1_odd : (184683593729 : ℕ) % 2 = 1 := by decide +kernel
#print axioms witness_31_1

set_option maxRecDepth 100000 in
theorem witness_35_2 : (19035295055873 : ℕ) ∣ 11 ^ 34359738368 + 1 := by
  have h0 : (11 : ℕ) ^ 1 % 19035295055873 = 11 := by decide +kernel
  have h1 : (11 : ℕ) ^ 2 % 19035295055873 = 121 := by
    rw [show (2 : ℕ) = 1 * 2 by decide, pow_mul, Nat.pow_mod, h0] <;> decide +kernel
  have h2 : (11 : ℕ) ^ 4 % 19035295055873 = 14641 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Nat.pow_mod, h1] <;> decide +kernel
  have h3 : (11 : ℕ) ^ 8 % 19035295055873 = 214358881 := by
    rw [show (8 : ℕ) = 4 * 2 by decide, pow_mul, Nat.pow_mod, h2] <;> decide +kernel
  have h4 : (11 : ℕ) ^ 16 % 19035295055873 = 17562893750612 := by
    rw [show (16 : ℕ) = 8 * 2 by decide, pow_mul, Nat.pow_mod, h3] <;> decide +kernel
  have h5 : (11 : ℕ) ^ 32 % 19035295055873 = 2541778757539 := by
    rw [show (32 : ℕ) = 16 * 2 by decide, pow_mul, Nat.pow_mod, h4] <;> decide +kernel
  have h6 : (11 : ℕ) ^ 64 % 19035295055873 = 11278881677439 := by
    rw [show (64 : ℕ) = 32 * 2 by decide, pow_mul, Nat.pow_mod, h5] <;> decide +kernel
  have h7 : (11 : ℕ) ^ 128 % 19035295055873 = 17483639795854 := by
    rw [show (128 : ℕ) = 64 * 2 by decide, pow_mul, Nat.pow_mod, h6] <;> decide +kernel
  have h8 : (11 : ℕ) ^ 256 % 19035295055873 = 2152606761994 := by
    rw [show (256 : ℕ) = 128 * 2 by decide, pow_mul, Nat.pow_mod, h7] <;> decide +kernel
  have h9 : (11 : ℕ) ^ 512 % 19035295055873 = 13702319319897 := by
    rw [show (512 : ℕ) = 256 * 2 by decide, pow_mul, Nat.pow_mod, h8] <;> decide +kernel
  have h10 : (11 : ℕ) ^ 1024 % 19035295055873 = 8854914810709 := by
    rw [show (1024 : ℕ) = 512 * 2 by decide, pow_mul, Nat.pow_mod, h9] <;> decide +kernel
  have h11 : (11 : ℕ) ^ 2048 % 19035295055873 = 12597323474189 := by
    rw [show (2048 : ℕ) = 1024 * 2 by decide, pow_mul, Nat.pow_mod, h10] <;> decide +kernel
  have h12 : (11 : ℕ) ^ 4096 % 19035295055873 = 12307713479016 := by
    rw [show (4096 : ℕ) = 2048 * 2 by decide, pow_mul, Nat.pow_mod, h11] <;> decide +kernel
  have h13 : (11 : ℕ) ^ 8192 % 19035295055873 = 11987078749838 := by
    rw [show (8192 : ℕ) = 4096 * 2 by decide, pow_mul, Nat.pow_mod, h12] <;> decide +kernel
  have h14 : (11 : ℕ) ^ 16384 % 19035295055873 = 4866689148376 := by
    rw [show (16384 : ℕ) = 8192 * 2 by decide, pow_mul, Nat.pow_mod, h13] <;> decide +kernel
  have h15 : (11 : ℕ) ^ 32768 % 19035295055873 = 1405533680282 := by
    rw [show (32768 : ℕ) = 16384 * 2 by decide, pow_mul, Nat.pow_mod, h14] <;> decide +kernel
  have h16 : (11 : ℕ) ^ 65536 % 19035295055873 = 18398939756456 := by
    rw [show (65536 : ℕ) = 32768 * 2 by decide, pow_mul, Nat.pow_mod, h15] <;> decide +kernel
  have h17 : (11 : ℕ) ^ 131072 % 19035295055873 = 18220668404297 := by
    rw [show (131072 : ℕ) = 65536 * 2 by decide, pow_mul, Nat.pow_mod, h16] <;> decide +kernel
  have h18 : (11 : ℕ) ^ 262144 % 19035295055873 = 4386577893726 := by
    rw [show (262144 : ℕ) = 131072 * 2 by decide, pow_mul, Nat.pow_mod, h17] <;> decide +kernel
  have h19 : (11 : ℕ) ^ 524288 % 19035295055873 = 8391093344705 := by
    rw [show (524288 : ℕ) = 262144 * 2 by decide, pow_mul, Nat.pow_mod, h18] <;> decide +kernel
  have h20 : (11 : ℕ) ^ 1048576 % 19035295055873 = 7137566779969 := by
    rw [show (1048576 : ℕ) = 524288 * 2 by decide, pow_mul, Nat.pow_mod, h19] <;> decide +kernel
  have h21 : (11 : ℕ) ^ 2097152 % 19035295055873 = 6763650947330 := by
    rw [show (2097152 : ℕ) = 1048576 * 2 by decide, pow_mul, Nat.pow_mod, h20] <;> decide +kernel
  have h22 : (11 : ℕ) ^ 4194304 % 19035295055873 = 5322242450830 := by
    rw [show (4194304 : ℕ) = 2097152 * 2 by decide, pow_mul, Nat.pow_mod, h21] <;> decide +kernel
  have h23 : (11 : ℕ) ^ 8388608 % 19035295055873 = 12188864603608 := by
    rw [show (8388608 : ℕ) = 4194304 * 2 by decide, pow_mul, Nat.pow_mod, h22] <;> decide +kernel
  have h24 : (11 : ℕ) ^ 16777216 % 19035295055873 = 11881343148883 := by
    rw [show (16777216 : ℕ) = 8388608 * 2 by decide, pow_mul, Nat.pow_mod, h23] <;> decide +kernel
  have h25 : (11 : ℕ) ^ 33554432 % 19035295055873 = 2280979050877 := by
    rw [show (33554432 : ℕ) = 16777216 * 2 by decide, pow_mul, Nat.pow_mod, h24] <;> decide +kernel
  have h26 : (11 : ℕ) ^ 67108864 % 19035295055873 = 12006552880565 := by
    rw [show (67108864 : ℕ) = 33554432 * 2 by decide, pow_mul, Nat.pow_mod, h25] <;> decide +kernel
  have h27 : (11 : ℕ) ^ 134217728 % 19035295055873 = 14395082640972 := by
    rw [show (134217728 : ℕ) = 67108864 * 2 by decide, pow_mul, Nat.pow_mod, h26] <;> decide +kernel
  have h28 : (11 : ℕ) ^ 268435456 % 19035295055873 = 10219366420577 := by
    rw [show (268435456 : ℕ) = 134217728 * 2 by decide, pow_mul, Nat.pow_mod, h27] <;> decide +kernel
  have h29 : (11 : ℕ) ^ 536870912 % 19035295055873 = 12358571447331 := by
    rw [show (536870912 : ℕ) = 268435456 * 2 by decide, pow_mul, Nat.pow_mod, h28] <;> decide +kernel
  have h30 : (11 : ℕ) ^ 1073741824 % 19035295055873 = 16233324995768 := by
    rw [show (1073741824 : ℕ) = 536870912 * 2 by decide, pow_mul, Nat.pow_mod, h29] <;> decide +kernel
  have h31 : (11 : ℕ) ^ 2147483648 % 19035295055873 = 5391558510360 := by
    rw [show (2147483648 : ℕ) = 1073741824 * 2 by decide, pow_mul, Nat.pow_mod, h30] <;> decide +kernel
  have h32 : (11 : ℕ) ^ 4294967296 % 19035295055873 = 12553421724335 := by
    rw [show (4294967296 : ℕ) = 2147483648 * 2 by decide, pow_mul, Nat.pow_mod, h31] <;> decide +kernel
  have h33 : (11 : ℕ) ^ 8589934592 % 19035295055873 = 17439710623187 := by
    rw [show (8589934592 : ℕ) = 4294967296 * 2 by decide, pow_mul, Nat.pow_mod, h32] <;> decide +kernel
  have h34 : (11 : ℕ) ^ 17179869184 % 19035295055873 = 6437617568613 := by
    rw [show (17179869184 : ℕ) = 8589934592 * 2 by decide, pow_mul, Nat.pow_mod, h33] <;> decide +kernel
  have h35 : (11 : ℕ) ^ 34359738368 % 19035295055873 = 19035295055872 := by
    rw [show (34359738368 : ℕ) = 17179869184 * 2 by decide, pow_mul, Nat.pow_mod, h34] <;> decide +kernel
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, h35] <;> decide +kernel

theorem witness_35_2_mod3 : (19035295055873 : ℕ) % 3 = 2 := by decide +kernel
theorem witness_35_2_odd : (19035295055873 : ℕ) % 2 = 1 := by decide +kernel
#print axioms witness_35_2

set_option maxRecDepth 100000 in
theorem witness_35_3 : (5017758752309249 : ℕ) ∣ 11 ^ 34359738368 + 1 := by
  have h0 : (11 : ℕ) ^ 1 % 5017758752309249 = 11 := by decide +kernel
  have h1 : (11 : ℕ) ^ 2 % 5017758752309249 = 121 := by
    rw [show (2 : ℕ) = 1 * 2 by decide, pow_mul, Nat.pow_mod, h0] <;> decide +kernel
  have h2 : (11 : ℕ) ^ 4 % 5017758752309249 = 14641 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Nat.pow_mod, h1] <;> decide +kernel
  have h3 : (11 : ℕ) ^ 8 % 5017758752309249 = 214358881 := by
    rw [show (8 : ℕ) = 4 * 2 by decide, pow_mul, Nat.pow_mod, h2] <;> decide +kernel
  have h4 : (11 : ℕ) ^ 16 % 5017758752309249 = 789901092788920 := by
    rw [show (16 : ℕ) = 8 * 2 by decide, pow_mul, Nat.pow_mod, h3] <;> decide +kernel
  have h5 : (11 : ℕ) ^ 32 % 5017758752309249 = 4887250232401544 := by
    rw [show (32 : ℕ) = 16 * 2 by decide, pow_mul, Nat.pow_mod, h4] <;> decide +kernel
  have h6 : (11 : ℕ) ^ 64 % 5017758752309249 = 2728765537027519 := by
    rw [show (64 : ℕ) = 32 * 2 by decide, pow_mul, Nat.pow_mod, h5] <;> decide +kernel
  have h7 : (11 : ℕ) ^ 128 % 5017758752309249 = 979106099232917 := by
    rw [show (128 : ℕ) = 64 * 2 by decide, pow_mul, Nat.pow_mod, h6] <;> decide +kernel
  have h8 : (11 : ℕ) ^ 256 % 5017758752309249 = 143007851395347 := by
    rw [show (256 : ℕ) = 128 * 2 by decide, pow_mul, Nat.pow_mod, h7] <;> decide +kernel
  have h9 : (11 : ℕ) ^ 512 % 5017758752309249 = 4791264618757724 := by
    rw [show (512 : ℕ) = 256 * 2 by decide, pow_mul, Nat.pow_mod, h8] <;> decide +kernel
  have h10 : (11 : ℕ) ^ 1024 % 5017758752309249 = 3073943132732579 := by
    rw [show (1024 : ℕ) = 512 * 2 by decide, pow_mul, Nat.pow_mod, h9] <;> decide +kernel
  have h11 : (11 : ℕ) ^ 2048 % 5017758752309249 = 3433293574327576 := by
    rw [show (2048 : ℕ) = 1024 * 2 by decide, pow_mul, Nat.pow_mod, h10] <;> decide +kernel
  have h12 : (11 : ℕ) ^ 4096 % 5017758752309249 = 2956224150548130 := by
    rw [show (4096 : ℕ) = 2048 * 2 by decide, pow_mul, Nat.pow_mod, h11] <;> decide +kernel
  have h13 : (11 : ℕ) ^ 8192 % 5017758752309249 = 2502180134181761 := by
    rw [show (8192 : ℕ) = 4096 * 2 by decide, pow_mul, Nat.pow_mod, h12] <;> decide +kernel
  have h14 : (11 : ℕ) ^ 16384 % 5017758752309249 = 4007941445676601 := by
    rw [show (16384 : ℕ) = 8192 * 2 by decide, pow_mul, Nat.pow_mod, h13] <;> decide +kernel
  have h15 : (11 : ℕ) ^ 32768 % 5017758752309249 = 2367427482617262 := by
    rw [show (32768 : ℕ) = 16384 * 2 by decide, pow_mul, Nat.pow_mod, h14] <;> decide +kernel
  have h16 : (11 : ℕ) ^ 65536 % 5017758752309249 = 4472858446400777 := by
    rw [show (65536 : ℕ) = 32768 * 2 by decide, pow_mul, Nat.pow_mod, h15] <;> decide +kernel
  have h17 : (11 : ℕ) ^ 131072 % 5017758752309249 = 184238632977019 := by
    rw [show (131072 : ℕ) = 65536 * 2 by decide, pow_mul, Nat.pow_mod, h16] <;> decide +kernel
  have h18 : (11 : ℕ) ^ 262144 % 5017758752309249 = 3922049842325244 := by
    rw [show (262144 : ℕ) = 131072 * 2 by decide, pow_mul, Nat.pow_mod, h17] <;> decide +kernel
  have h19 : (11 : ℕ) ^ 524288 % 5017758752309249 = 5007717522230314 := by
    rw [show (524288 : ℕ) = 262144 * 2 by decide, pow_mul, Nat.pow_mod, h18] <;> decide +kernel
  have h20 : (11 : ℕ) ^ 1048576 % 5017758752309249 = 526349262383535 := by
    rw [show (1048576 : ℕ) = 524288 * 2 by decide, pow_mul, Nat.pow_mod, h19] <;> decide +kernel
  have h21 : (11 : ℕ) ^ 2097152 % 5017758752309249 = 52375355264570 := by
    rw [show (2097152 : ℕ) = 1048576 * 2 by decide, pow_mul, Nat.pow_mod, h20] <;> decide +kernel
  have h22 : (11 : ℕ) ^ 4194304 % 5017758752309249 = 4785647360690841 := by
    rw [show (4194304 : ℕ) = 2097152 * 2 by decide, pow_mul, Nat.pow_mod, h21] <;> decide +kernel
  have h23 : (11 : ℕ) ^ 8388608 % 5017758752309249 = 2894589990401459 := by
    rw [show (8388608 : ℕ) = 4194304 * 2 by decide, pow_mul, Nat.pow_mod, h22] <;> decide +kernel
  have h24 : (11 : ℕ) ^ 16777216 % 5017758752309249 = 2024458364000580 := by
    rw [show (16777216 : ℕ) = 8388608 * 2 by decide, pow_mul, Nat.pow_mod, h23] <;> decide +kernel
  have h25 : (11 : ℕ) ^ 33554432 % 5017758752309249 = 2243494019191081 := by
    rw [show (33554432 : ℕ) = 16777216 * 2 by decide, pow_mul, Nat.pow_mod, h24] <;> decide +kernel
  have h26 : (11 : ℕ) ^ 67108864 % 5017758752309249 = 1590375218819154 := by
    rw [show (67108864 : ℕ) = 33554432 * 2 by decide, pow_mul, Nat.pow_mod, h25] <;> decide +kernel
  have h27 : (11 : ℕ) ^ 134217728 % 5017758752309249 = 4121232895751752 := by
    rw [show (134217728 : ℕ) = 67108864 * 2 by decide, pow_mul, Nat.pow_mod, h26] <;> decide +kernel
  have h28 : (11 : ℕ) ^ 268435456 % 5017758752309249 = 1969541186677020 := by
    rw [show (268435456 : ℕ) = 134217728 * 2 by decide, pow_mul, Nat.pow_mod, h27] <;> decide +kernel
  have h29 : (11 : ℕ) ^ 536870912 % 5017758752309249 = 4325619071653805 := by
    rw [show (536870912 : ℕ) = 268435456 * 2 by decide, pow_mul, Nat.pow_mod, h28] <;> decide +kernel
  have h30 : (11 : ℕ) ^ 1073741824 % 5017758752309249 = 4469569189079915 := by
    rw [show (1073741824 : ℕ) = 536870912 * 2 by decide, pow_mul, Nat.pow_mod, h29] <;> decide +kernel
  have h31 : (11 : ℕ) ^ 2147483648 % 5017758752309249 = 2843088770356373 := by
    rw [show (2147483648 : ℕ) = 1073741824 * 2 by decide, pow_mul, Nat.pow_mod, h30] <;> decide +kernel
  have h32 : (11 : ℕ) ^ 4294967296 % 5017758752309249 = 3271547638563631 := by
    rw [show (4294967296 : ℕ) = 2147483648 * 2 by decide, pow_mul, Nat.pow_mod, h31] <;> decide +kernel
  have h33 : (11 : ℕ) ^ 8589934592 % 5017758752309249 = 129107814549825 := by
    rw [show (8589934592 : ℕ) = 4294967296 * 2 by decide, pow_mul, Nat.pow_mod, h32] <;> decide +kernel
  have h34 : (11 : ℕ) ^ 17179869184 % 5017758752309249 = 1521078334166972 := by
    rw [show (17179869184 : ℕ) = 8589934592 * 2 by decide, pow_mul, Nat.pow_mod, h33] <;> decide +kernel
  have h35 : (11 : ℕ) ^ 34359738368 % 5017758752309249 = 5017758752309248 := by
    rw [show (34359738368 : ℕ) = 17179869184 * 2 by decide, pow_mul, Nat.pow_mod, h34] <;> decide +kernel
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, h35] <;> decide +kernel

theorem witness_35_3_mod3 : (5017758752309249 : ℕ) % 3 = 2 := by decide +kernel
theorem witness_35_3_odd : (5017758752309249 : ℕ) % 2 = 1 := by decide +kernel
#print axioms witness_35_3

end AmfixXx.Dzielnik1052
