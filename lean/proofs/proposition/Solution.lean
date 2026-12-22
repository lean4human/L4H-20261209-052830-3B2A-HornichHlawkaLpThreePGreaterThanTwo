import Target

/- The finite part of the conjecture fails: the inequality holds for 2 < p ≤ 2.001.
   A strict violation would give a normalized quadruple with a negative total cost.
   We show that the three coordinate costs instead have nonnegative sum. -/

private theorem hh_tangent_at_one (p x : ℝ) (hp : 1 ≤ p) (hx : 0 ≤ x) :
    1 + p * (x - 1) ≤ x ^ p := by
  rcases hx.eq_or_lt with h | hx
  · subst x
    exact le_trans (by linarith : 1 + p * ((0 : ℝ) - 1) ≤ 0) (Real.rpow_nonneg le_rfl p)
  let y := 1 + p * (x - 1)
  change y ≤ x ^ p
  by_cases hy : 0 < y
  · apply (Real.log_le_log_iff hy (Real.rpow_pos_of_pos hx p)).mp
    rw [Real.log_rpow hx]
    have h₁ := Real.log_le_sub_one_of_pos (div_pos hy hx)
    have h₂ := Real.log_le_sub_one_of_pos (div_pos zero_lt_one hx)
    rw [Real.log_div hy.ne' hx.ne'] at h₁
    rw [Real.log_div one_ne_zero hx.ne', Real.log_one] at h₂
    have h₃ := mul_le_mul_of_nonneg_right h₁ hx.le
    have h₄ := mul_le_mul_of_nonneg_right h₂ hx.le
    rw [sub_mul (y / x), div_mul_cancel₀ _ hx.ne', one_mul] at h₃
    rw [sub_mul (1 / x), div_mul_cancel₀ _ hx.ne', one_mul] at h₄
    have h₅ := add_le_add h₃ (mul_le_mul_of_nonneg_left h₄ (sub_nonneg.mpr hp))
    have heq : y - x + (p - 1) * (1 - x) = 0 := by unfold y; ring
    rw [heq] at h₅
    apply le_of_mul_le_mul_right _ hx
    apply sub_nonpos.mp
    calc
      _ = (Real.log y - Real.log x) * x + (p - 1) * ((0 - Real.log x) * x) := by ring
      _ ≤ 0 := h₅
  · exact (le_of_not_gt hy).trans (Real.rpow_nonneg hx.le p)

theorem hh_square_rpow (p t : ℝ) : (t^2) ^ (p/2) = |t| ^ p := by
  rw [← sq_abs t, ← Real.rpow_two, ← Real.rpow_mul (abs_nonneg t),
    show (2 : ℝ) * (p/2) = p by ring]

theorem hh_norm_rpow (p : ℝ) (hp : 0 < p) (x : Fin 3 → ℝ) :
    (hornichHlawkaLpThreeNorm p x) ^ p = |x 0| ^ p + |x 1| ^ p + |x 2| ^ p := by
  unfold hornichHlawkaLpThreeNorm
  rw [one_div, Real.rpow_inv_rpow (by positivity) hp.ne']

theorem hh_norm_nonneg (p : ℝ) (x : Fin 3 → ℝ) : 0 ≤ hornichHlawkaLpThreeNorm p x := by
  unfold hornichHlawkaLpThreeNorm
  positivity

theorem hh_norm_neg (p : ℝ) (v : Fin 3 → ℝ) :
    hornichHlawkaLpThreeNorm p (-v) = hornichHlawkaLpThreeNorm p v := by
  simp [hornichHlawkaLpThreeNorm]

theorem hh_norm_smul (p : ℝ) (hp : 0 < p) (t : ℝ) (v : Fin 3 → ℝ) :
    hornichHlawkaLpThreeNorm p (t • v) = |t| * hornichHlawkaLpThreeNorm p v := by
  unfold hornichHlawkaLpThreeNorm
  simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
  rw [Real.mul_rpow (abs_nonneg t) (abs_nonneg _), Real.mul_rpow (abs_nonneg t) (abs_nonneg _),
    Real.mul_rpow (abs_nonneg t) (abs_nonneg _), ← mul_add, ← mul_add,
    Real.mul_rpow (Real.rpow_nonneg (abs_nonneg t) p)
      (by positivity),
    one_div, Real.rpow_rpow_inv (abs_nonneg t) hp.ne']

theorem hh_eq_zero_of_norm_eq_zero (p : ℝ) (v : Fin 3 → ℝ)
    (h : hornichHlawkaLpThreeNorm p v = 0) : v = 0 := by
  unfold hornichHlawkaLpThreeNorm at h
  have h0 := Real.rpow_nonneg (abs_nonneg (v 0)) p
  have h1 := Real.rpow_nonneg (abs_nonneg (v 1)) p
  have h2 := Real.rpow_nonneg (abs_nonneg (v 2)) p
  rw [Real.rpow_eq_zero_iff_of_nonneg (add_nonneg (add_nonneg h0 h1) h2)] at h
  obtain ⟨hs, -⟩ := h
  have coord : ∀ i : Fin 3, |v i| ^ p = 0 → v i = 0 := fun i hi => by
    rw [Real.rpow_eq_zero_iff_of_nonneg (abs_nonneg _)] at hi
    exact abs_eq_zero.mp hi.1
  funext i
  fin_cases i
  · exact coord 0 (by linarith)
  · exact coord 1 (by linarith)
  · exact coord 2 (by linarith)

theorem hh_unit_direction (p : ℝ) (hp : 0 < p) (w : Fin 3 → ℝ) :
    ∃ q : Fin 3 → ℝ, hornichHlawkaLpThreeNorm p q = 1 ∧
      ∀ i, hornichHlawkaLpThreeNorm p w * q i = w i := by
  rcases (hh_norm_nonneg p w).eq_or_lt with hw | hw
  · refine ⟨fun i => if i = 0 then 1 else 0, ?_, ?_⟩
    · norm_num [hornichHlawkaLpThreeNorm, Real.zero_rpow hp.ne']
    · intro i
      rw [← hw, zero_mul]
      exact (congrFun (hh_eq_zero_of_norm_eq_zero p w hw.symm) i).symm
  · refine ⟨(hornichHlawkaLpThreeNorm p w)⁻¹ • w, ?_, ?_⟩
    · rw [hh_norm_smul p hp, abs_of_pos (inv_pos.mpr hw), inv_mul_cancel₀ hw.ne']
    · intro i
      rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hw.ne', one_mul]

theorem hh_unit_sum (e : ℝ) (he : 0 < e) (q : Fin 3 → ℝ)
    (hq : hornichHlawkaLpThreeNorm (2 + e) q = 1) :
    |q 0| ^ (2 + e) + |q 1| ^ (2 + e) + |q 2| ^ (2 + e) = 1 := by
  rw [← hh_norm_rpow (2 + e) (by linarith) q, hq, Real.one_rpow]

theorem hh_unit_coordinates (e : ℝ) (he : 0 < e) (x : Fin 3 → ℝ)
    (hx : hornichHlawkaLpThreeNorm (2+e) x = 1) :
    (|x 0| ≤ 1 ∧ |x 1| ≤ 1 ∧ |x 2| ≤ 1) ∧ (1/3 ≤ |x 0| ∨ 1/3 ≤ |x 1| ∨ 1/3 ≤ |x 2|) := by
  have hp : 0 < 2+e := by linarith
  have hs := hh_unit_sum e he x hx
  have h0 := Real.rpow_nonneg (abs_nonneg (x 0)) (2+e)
  have h1 := Real.rpow_nonneg (abs_nonneg (x 1)) (2+e)
  have h2 := Real.rpow_nonneg (abs_nonneg (x 2)) (2+e)
  have hn (r : ℝ) (h : |r|^(2+e) ≤ 1) : |r| ≤ 1 := by
    exact (Real.rpow_le_rpow_iff (abs_nonneg r) zero_le_one hp).mp (by rwa [Real.one_rpow])
  have ha := hn (x 0) (by linarith)
  have hb := hn (x 1) (by linarith)
  have hc := hn (x 2) (by linarith)
  refine ⟨⟨ha,hb,hc⟩,?_⟩
  have hu (r : ℝ) (h : |r| ≤ 1) : |r|^(2+e) ≤ |r| := by
    exact Real.rpow_le_self_of_le_one (abs_nonneg r) h (by linarith)
  rcases le_or_gt (1/3:ℝ) |x 0| with h | h
  · exact Or.inl h
  rcases le_or_gt (1/3:ℝ) |x 1| with h' | h'
  · exact Or.inr (Or.inl h')
  exact Or.inr (Or.inr (by linarith only [h,h',hs,hu _ ha,hu _ hb,hu _ hc]))

/- On a p-unit vector, each squared coordinate exceeds its p-power by at most
   1/2000. The sum of squares therefore lies between 1 and 1.01. -/

noncomputable def hh_energy (x : Fin 3 → ℝ) : ℝ := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2

theorem hh_unit_energy (e : ℝ) (he : 0 < e) (he1 : e ≤ 1/1000) (q : Fin 3 → ℝ)
    (hq : hornichHlawkaLpThreeNorm (2+e) q = 1) :
    1 ≤ hh_energy q ∧ hh_energy q ≤ 101/100 := by
  have hs := hh_unit_sum e he q hq
  obtain ⟨h₀,h₁,h₂⟩ := (hh_unit_coordinates e he q hq).1
  have lo (t : ℝ) (ht : |t| ≤ 1) : |t|^(2+e) ≤ t^2 := by
    rw [← hh_square_rpow]
    exact Real.rpow_le_self_of_le_one (sq_nonneg _) (by nlinarith [sq_abs t, abs_nonneg t])
      (by linarith)
  have hi (t : ℝ) : t^2 ≤ |t|^(2+e) + 1/2000 := by
    have h := hh_tangent_at_one ((2+e)/2) (t^2) (by linarith) (sq_nonneg t)
    rw [hh_square_rpow] at h
    linarith only [h, he1, mul_nonneg he.le (sq_nonneg t)]
  unfold hh_energy
  constructor
  · linarith only [hs, lo _ h₀, lo _ h₁, lo _ h₂]
  · linarith only [hs, hi (q 0), hi (q 1), hi (q 2)]

theorem hh_energy_bounds (e : ℝ) (he : 0 < e) (he1 : e ≤ 1/1000) (w : Fin 3 → ℝ) :
    let n := hornichHlawkaLpThreeNorm (2+e) w
    n^2 ≤ hh_energy w ∧ hh_energy w ≤ 101/100 * n^2 := by
  intro n
  obtain ⟨q,hq,hw⟩ := hh_unit_direction (2+e) (by linarith) w
  obtain ⟨lo,hi⟩ := hh_unit_energy e he he1 q hq
  have h : hh_energy w = n^2 * hh_energy q := by
    unfold hh_energy
    rw [← hw 0, ← hw 1, ← hw 2]
    unfold n
    ring
  rw [h]
  constructor
  · exact le_mul_of_one_le_right (sq_nonneg _) lo
  · rw [mul_comm (n^2)]
    exact mul_le_mul_of_nonneg_right hi (sq_nonneg n)

theorem hh_pair_bound (e : ℝ) (he : 0 < e) (he1 : e ≤ 1/1000) (x y z : Fin 3 → ℝ) :
    let n := hornichHlawkaLpThreeNorm (2+e)
    (n (x+y) + n (y+z) + n (z+x))^2 ≤
      303/100 * (n x ^ 2 + n y ^ 2 + n z ^ 2 + n (x+y+z) ^ 2) := by
  intro n
  have identity : hh_energy (x+y) + hh_energy (y+z) + hh_energy (z+x) =
      hh_energy x + hh_energy y + hh_energy z + hh_energy (x+y+z) := by
    simp only [hh_energy, Pi.add_apply]
    ring
  have mean (a b c : ℝ) : (a+b+c)^2 ≤ 3 * (a^2+b^2+c^2) := by
    linarith only [sq_nonneg (a-b), sq_nonneg (b-c), sq_nonneg (c-a)]
  have h := hh_energy_bounds e he he1
  linarith only [identity, mean (n (x+y)) (n (y+z)) (n (z+x)),
    (h (x+y)).1, (h (y+z)).1, (h (z+x)).1, (h x).2, (h y).2, (h z).2, (h (x+y+z)).2]

/- Any strict violation gives a zero-sum quadruple. Sort its four lengths, then
   divide by the second largest. Complementary pairs have the same norm. -/

def hhNormalizedViolation (p : ℝ) : Prop :=
    ∃ (x u v : Fin 3 → ℝ) (b c : ℝ), let n := hornichHlawkaLpThreeNorm p
    n x = 1 ∧ n u = 1 ∧ n v = 1 ∧ 0 < c ∧ c ≤ b ∧ b ≤ 1 ∧ 1 ≤ n (x + b • u + c • v) ∧
    1 + b + c + n (x + b • u + c • v) < n (x + b • u) + n (b • u + c • v) + n (c • v + x)

theorem hh_complementary_pairs (p : ℝ) {a b c d : Fin 3 → ℝ} (hs : a + b + c + d = 0) :
    hornichHlawkaLpThreeNorm p (c + d) = hornichHlawkaLpThreeNorm p (a + b) := by
  rw [show c + d = -(a + b) by linear_combination hs, hh_norm_neg]

theorem hh_rescale (p : ℝ) (hp : 2 < p) (a b c d : Fin 3 → ℝ) (hs : a + b + c + d = 0)
    (hV : hornichHlawkaLpThreeNorm p a + hornichHlawkaLpThreeNorm p b +
      hornichHlawkaLpThreeNorm p c + hornichHlawkaLpThreeNorm p d <
      hornichHlawkaLpThreeNorm p (a + b) + hornichHlawkaLpThreeNorm p (b + c) +
      hornichHlawkaLpThreeNorm p (c + a))
    (had : hornichHlawkaLpThreeNorm p a ≤ hornichHlawkaLpThreeNorm p d)
    (hab : hornichHlawkaLpThreeNorm p b ≤ hornichHlawkaLpThreeNorm p a)
    (hbc : hornichHlawkaLpThreeNorm p c ≤ hornichHlawkaLpThreeNorm p b) :
    hhNormalizedViolation p := by
  have hp0 : 0 < p := by linarith
  have hc : 0 < hornichHlawkaLpThreeNorm p c := by
    rcases (hh_norm_nonneg p c).eq_or_lt with h0 | h0
    · exfalso
      have hc0 := hh_eq_zero_of_norm_eq_zero p c h0.symm
      subst hc0
      have hd : hornichHlawkaLpThreeNorm p (a + b) = hornichHlawkaLpThreeNorm p d :=
        (hh_complementary_pairs p (show 0 + d + a + b = 0 by linear_combination hs)).trans (by rw [zero_add])
      rw [add_zero, zero_add, hd] at hV
      linarith
    · exact h0
  have hb : 0 < hornichHlawkaLpThreeNorm p b := lt_of_lt_of_le hc hbc
  have ha : 0 < hornichHlawkaLpThreeNorm p a := lt_of_lt_of_le hb hab
  set L := hornichHlawkaLpThreeNorm p a with hL
  set B := hornichHlawkaLpThreeNorm p b with hB
  set C := hornichHlawkaLpThreeNorm p c with hC
  have hu : (B / L) • (B⁻¹ • b) = L⁻¹ • b := by
    rw [smul_smul, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hb.ne', one_mul]
  have hv : (C / L) • (C⁻¹ • c) = L⁻¹ • c := by
    rw [smul_smul, div_eq_mul_inv, mul_right_comm, mul_inv_cancel₀ hc.ne', one_mul]
  have habs : |L⁻¹| = L⁻¹ := abs_of_pos (inv_pos.mpr ha)
  have hsum : a + b + c = -d := by linear_combination hs
  unfold hhNormalizedViolation
  refine ⟨L⁻¹ • a, B⁻¹ • b, C⁻¹ • c, B / L, C / L, ?_⟩
  dsimp only
  rw [hu, hv, ← smul_add, ← smul_add, ← smul_add, ← smul_add, hsum]
  simp only [hh_norm_smul p hp0, habs, abs_of_pos (inv_pos.mpr hb), abs_of_pos (inv_pos.mpr hc),
    hh_norm_neg]
  rw [← hL, ← hB, ← hC]
  refine ⟨inv_mul_cancel₀ ha.ne', inv_mul_cancel₀ hb.ne', inv_mul_cancel₀ hc.ne',
    div_pos hc ha, div_le_div_of_nonneg_right hbc ha.le, (div_le_one ha).mpr hab, ?_, ?_⟩
  · rw [← div_eq_inv_mul, one_le_div ha]
    exact had
  · have key := mul_lt_mul_of_pos_left hV (inv_pos.mpr ha)
    simp only [mul_add, inv_mul_cancel₀ ha.ne'] at key
    rw [div_eq_inv_mul, div_eq_inv_mul]
    linarith

theorem hh_sort_lengths (p : ℝ) (hp : 2 < p) (a b c d : Fin 3 → ℝ) (hs : a + b + c + d = 0)
    (hV : hornichHlawkaLpThreeNorm p a + hornichHlawkaLpThreeNorm p b +
      hornichHlawkaLpThreeNorm p c + hornichHlawkaLpThreeNorm p d <
      hornichHlawkaLpThreeNorm p (a + b) + hornichHlawkaLpThreeNorm p (b + c) +
      hornichHlawkaLpThreeNorm p (c + a)) :
    hhNormalizedViolation p := by
  wlog had : hornichHlawkaLpThreeNorm p a ≤ hornichHlawkaLpThreeNorm p d generalizing a b c d
  · have e1 := hh_complementary_pairs p (show c + a + d + b = 0 by linear_combination hs)
    have e2 := hh_complementary_pairs p (show a + b + c + d = 0 from hs)
    exact this d b c a (by linear_combination hs) (by linarith) (by linarith)
  wlog hbd : hornichHlawkaLpThreeNorm p b ≤ hornichHlawkaLpThreeNorm p d generalizing a b c d
  · have e1 := hh_complementary_pairs p (show b + c + a + d = 0 by linear_combination hs)
    have e2 := hh_complementary_pairs p (show a + b + d + c = 0 by linear_combination hs)
    exact this a d c b (by linear_combination hs) (by linarith) (by linarith) (by linarith)
  wlog hcd : hornichHlawkaLpThreeNorm p c ≤ hornichHlawkaLpThreeNorm p d generalizing a b c d
  · have e2 := hh_complementary_pairs p (show b + c + d + a = 0 by linear_combination hs)
    have e3 := hh_complementary_pairs p (show c + a + b + d = 0 by linear_combination hs)
    exact this a b d c (by linear_combination hs) (by linarith) (by linarith) (by linarith)
      (by linarith)
  have swap (u v : Fin 3 → ℝ) : hornichHlawkaLpThreeNorm p (u+v) =
      hornichHlawkaLpThreeNorm p (v+u) := by rw [add_comm]
  wlog hab : hornichHlawkaLpThreeNorm p b ≤ hornichHlawkaLpThreeNorm p a generalizing a b c d
  · have e1 := swap b a
    have e2 := swap a c
    have e3 := swap c b
    exact this b a c d (by linear_combination hs) (by linarith) hbd had hcd (by linarith)
  wlog hbc : hornichHlawkaLpThreeNorm p c ≤ hornichHlawkaLpThreeNorm p b generalizing a b c d
  · have e1 := swap b a
    have e2 := swap a c
    have e3 := swap c b
    rcases le_total (hornichHlawkaLpThreeNorm p c) (hornichHlawkaLpThreeNorm p a) with hca | hac
    · exact this a c b d (by linear_combination hs) (by linarith) had hcd hbd hca (by linarith)
    · exact this c a b d (by linear_combination hs) (by linarith) hcd had hbd hac hab
  exact hh_rescale p hp a b c d hs hV had hab hbc

theorem hh_normalize_violation (p : ℝ) (hp : 2 < p)
    (h : ¬ hornichHlawkaOnRealTriples (hornichHlawkaLpThreeNorm p)) :
    hhNormalizedViolation p := by
  unfold hornichHlawkaOnRealTriples at h
  push Not at h
  obtain ⟨x, y, z, hxyz⟩ := h
  refine hh_sort_lengths p hp x y z (-(x + y + z)) (by abel) ?_
  rw [hh_norm_neg]
  linarith

theorem hh_length_separation (e b c d : ℝ) (he : 0 < e) (he1 : e ≤ 1/1000)
    (hc : 0 < c) (hcb : c ≤ b) (hb : b ≤ 1) (hd : 1 ≤ d) (x y z : Fin 3 → ℝ)
    (hx : hornichHlawkaLpThreeNorm (2+e) x = 1) (hy : hornichHlawkaLpThreeNorm (2+e) y = b)
    (hz : hornichHlawkaLpThreeNorm (2+e) z = c) (ht : hornichHlawkaLpThreeNorm (2+e) (x+y+z) = d)
    (h : 1+b+c+d < hornichHlawkaLpThreeNorm (2+e) (x+y) +
      hornichHlawkaLpThreeNorm (2+e) (y+z) + hornichHlawkaLpThreeNorm (2+e) (z+x)) :
    5/4 * (b+c) < 1+d := by
  by_contra! hcon
  have hpb := hh_pair_bound e he he1 x y z
  dsimp only at hpb
  rw [hx, hy, hz, ht] at hpb
  have hT : 0 < 1+b+c+d := by linarith
  have h2 := pow_lt_pow_left₀ h hT.le (by decide : (2 : ℕ) ≠ 0)
  have hb2 : b^2 ≤ b := by nlinarith
  have hc2 : c^2 ≤ c := by nlinarith
  have hu : 0 ≤ (b+c) - 4/5 * (1+d) := by linarith
  have hd1 : 0 ≤ d - 1 := by linarith
  linarith only [hpb, h2, hb2, hc2, hu, hd1, mul_nonneg hu hd1, sq_nonneg (b+c-4/5*(1+d)),
    sq_nonneg (d-1)]

/- Scalar estimates for the signed power and the error above its tangent. -/

noncomputable def hhF (e x : ℝ) := |x| ^ e * x

noncomputable def hhB (e x y : ℝ) := |x| ^ (2 + e) - |y| ^ (2 + e) - (2+e) * hhF e y * (x-y)

theorem hh_power_split (e x : ℝ) (he : 0 < e) : |x| ^ (2+e) = |x| ^ e * x^2 := by
  rw [add_comm, Real.rpow_add' (abs_nonneg x) (by linarith : e + 2 ≠ 0), Real.rpow_two, sq_abs]

theorem hh_tangent_error (e x y : ℝ) (he : 0 < e) :
    (1+e/2) * |y|^e * (x-y)^2 ≤ hhB e x y := by
  have hpow : (1+e/2) * (y^2)^(e/2) * (x^2-y^2) ≤ (x^2)^(1+e/2)-(y^2)^(1+e/2) := by
    by_cases hy : y = 0
    · subst y
      rw [zero_pow (by decide : (2 : ℕ) ≠ 0), Real.zero_rpow (by linarith : e/2 ≠ 0),
        Real.zero_rpow (by linarith : 1+e/2 ≠ 0), mul_zero, zero_mul, sub_zero]
      positivity
    have hpos : 0 < y^2 := sq_pos_of_ne_zero hy
    have h := hh_tangent_at_one (1+e/2) (x^2/y^2) (by linarith) (by positivity)
    rw [Real.div_rpow (sq_nonneg x) hpos.le] at h
    have hz := (le_div_iff₀ (by positivity : 0 < (y^2)^(1+e/2))).mp h
    rw [show (y^2) ^ (1+e/2) = (y^2)^(e/2)*y^2 by rw [add_comm, Real.rpow_add_one hpos.ne']] at hz ⊢
    rw [le_sub_iff_add_le]
    refine le_trans (le_of_eq ?_) hz
    field_simp
    ring
  have sqp (a r : ℝ) : (a^2)^r = |a|^((2:ℝ)*r) := by
    rw [Real.rpow_mul (abs_nonneg _), Real.rpow_two, sq_abs]
  rw [sqp y, sqp x, sqp y (1+e/2), show (2:ℝ)*(e/2) = e by ring,
    show (2:ℝ)*(1+e/2) = 2+e by ring] at hpow
  unfold hhB hhF
  linarith only [hpow]

theorem hh_concave_power_bound (e x y : ℝ) (he : 0 < e) (he1 : e ≤ 1) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x^e-y^e)*y ≤ e*y^e*(x-y) := by
  rcases hy.eq_or_lt with hy | hy
  · subst y
    rw [Real.zero_rpow he.ne']; simp
  have hs := hh_tangent_at_one (1/e) ((x/y)^e)
  · have hr := hs ((one_le_div he).mpr he1) (by positivity)
    rw [one_div, Real.rpow_rpow_inv (by positivity) he.ne', Real.div_rpow hx hy.le] at hr
    have hy' := Real.rpow_pos_of_pos hy e
    field_simp at hr
    linarith only [hr]

noncomputable def hhR (x y : ℝ) := max |x| |y|

theorem hh_R_nonneg (x y : ℝ) : 0 ≤ hhR x y := le_trans (abs_nonneg _) (le_max_left _ _)

theorem hh_F_error (e x y : ℝ) (he : 0 < e) (he1 : e ≤ 1) :
    |hhF e x - hhF e y - (hhR x y)^e*(x-y)| ≤ e * (hhR x y)^e * |x-y| := by
  have aux (a b : ℝ) (h : |b| ≤ |a|) :
      |hhF e a - hhF e b - |a|^e*(a-b)| ≤ e * |a|^e * |a-b| := by
    have hm := Real.rpow_le_rpow (abs_nonneg b) h he.le
    have h₁ := hh_concave_power_bound e |a| |b| he he1 (abs_nonneg _) (abs_nonneg _)
    rw [show hhF e a - hhF e b - |a|^e*(a-b) = (|a|^e-|b|^e)*b by unfold hhF; ring,
      abs_mul, abs_of_nonneg (sub_nonneg.mpr hm)]
    exact h₁.trans (mul_le_mul (mul_le_mul_of_nonneg_left hm he.le) (abs_sub_abs_le_abs_sub a b)
      (sub_nonneg.mpr h) (by positivity))
  rcases le_total |y| |x| with h | h
  · rw [hhR, max_eq_left h]; exact aux x y h
  · rw [hhR, max_eq_right h, ← abs_neg, show -(hhF e x - hhF e y - |y| ^ e * (x-y)) =
        hhF e y - hhF e x - |y|^e*(y-x) by ring, abs_sub_comm x y]
    exact aux y x h

theorem hh_F_bounds (e x y : ℝ) (he : 0 < e) (he1 : e ≤ 1) :
    (1-e) * hhR x y ^ e * |x-y| ≤ |hhF e x - hhF e y| ∧
    |hhF e x - hhF e y| ≤ (1+e) * hhR x y ^ e * |x-y| := by
  have h := (abs_abs_sub_abs_le_abs_sub _ _).trans (hh_F_error e x y he he1)
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (hh_R_nonneg _ _) _)] at h
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  constructor <;> linarith only [h₁,h₂]

theorem hh_scale_two (e : ℝ) (he : 0 < e) (he1 : e ≤ 1/1000) : (2:ℝ)^e ≤ 1001/1000 := by
  have h := hh_concave_power_bound e 2 1 he (by linarith) (by norm_num) (by norm_num)
  rw [Real.one_rpow] at h
  linarith

theorem hh_scale_bounds (e : ℝ) (he : 0 < e) (he1 : e ≤ 1/1000) :
    (1024:ℝ)^e ≤ 1011/1000 ∧ (2^32:ℝ)^e ≤ 1033/1000 := by
  have h := hh_scale_two e he he1
  have h2 := Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) e
  constructor
  · rw [show (1024:ℝ) = 2^10 by norm_num, ← Real.rpow_natCast_mul (by norm_num),
      mul_comm, Real.rpow_mul_natCast (by norm_num)]
    exact le_trans (pow_le_pow_left₀ h2 h 10) (by norm_num)
  · rw [← Real.rpow_natCast_mul (by norm_num), mul_comm, Real.rpow_mul_natCast (by norm_num)]
    exact le_trans (pow_le_pow_left₀ h2 h 32) (by norm_num)

theorem hh_B_lower (e x y : ℝ) (he : 0 < e) (he1 : e ≤ 1/1000) :
    98/100 * hhR x y ^ e * (x-y)^2 ≤ hhB e x y := by
  have hy := Real.rpow_nonneg (abs_nonneg y) e
  by_cases h : hhR x y ≤ 1024*|y|
  · have hm := Real.rpow_le_rpow (hh_R_nonneg _ _) h he.le
    rw [Real.mul_rpow (by norm_num) (abs_nonneg _)] at hm
    have ht := hm.trans (mul_le_mul_of_nonneg_right (hh_scale_bounds e he he1).1 hy)
    have hl := mul_le_mul_of_nonneg_right he.le hy
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith only [ht,hl,hy]) (sq_nonneg (x-y)))
      (hh_tangent_error e x y he)
  · have hxy : |y| ≤ |x| := by
      by_contra hn
      rw [hhR,max_eq_right (le_of_not_ge hn)] at h
      linarith [abs_nonneg y]
    rw [hhR,max_eq_left hxy] at h ⊢
    have hh : 1024 * |y| ≤ |x| := le_of_not_ge h
    have hx := Real.rpow_nonneg (abs_nonneg x) e
    have hm := Real.rpow_le_rpow (abs_nonneg _) hxy he.le
    have hsq : (x-y)^2 ≤ (101/100) * x^2 := by
      have ha : |x-y| ≤ (1001/1000)*|x| := by linarith [abs_sub x y, abs_nonneg x]
      have hz := pow_le_pow_left₀ (abs_nonneg _) ha 2
      rw [mul_pow, sq_abs,sq_abs] at hz
      linarith [sq_nonneg x]
    have hcross : y*x ≤ x^2/1024 := by
      have ha := mul_le_mul_of_nonneg_right hh (abs_nonneg x)
      rw [mul_assoc, ← abs_mul, ← sq, sq_abs] at ha
      linarith [le_abs_self (y*x)]
    have hpos := mul_nonneg (by linarith : 0 ≤ 1+e) (mul_nonneg hy (sq_nonneg y))
    have bound : (2+e)*|y|^e * (y*x) ≤ (3*|x|^e)*(x^2/1024) := by
      have ht := mul_le_mul_of_nonneg_right (by linarith : 2+e ≤ 3) hy
      exact mul_le_mul_of_nonneg_left hcross (by positivity) |>.trans
        (mul_le_mul_of_nonneg_right (show (2+e)*|y|^e ≤ 3*|x|^e by linarith only [ht,hm]) (by positivity))
    unfold hhB hhF
    rw [hh_power_split _ _ he, hh_power_split _ _ he]
    linarith only [mul_le_mul_of_nonneg_left hsq hx,hpos,bound,mul_nonneg hx (sq_nonneg x)]

noncomputable def hhM (e x : ℝ) := hhF (e/2) x

theorem hh_M_distance (e x y : ℝ) (he : 0 < e) (he1 : e ≤ 1/1000) :
    997/1000 * hhR x y ^ e * (x-y)^2 ≤ (hhM e x - hhM e y)^2 ∧
    97/100 * (hhM e x - hhM e y)^2 ≤ hhB e x y := by
  have he2 : 0 < e/2 := by linarith
  have hR := hh_R_nonneg x y
  have h₀ := hh_F_bounds (e/2) x y he2 (by linarith)
  have hex : (hhR x y ^ (e/2)) ^ (2:ℕ) = hhR x y ^ e := by
    rw [← Real.rpow_mul_natCast hR, show e/2*((2:ℕ):ℝ) = e by norm_num]
  have hh := Real.rpow_nonneg hR (e/2)
  have hl : (999/1000) * hhR x y ^ (e/2) * |x-y| ≤ |hhM e x - hhM e y| :=
    le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith : (999:ℝ)/1000 ≤ 1-e/2) hh) (abs_nonneg _)) h₀.1
  have hu : |hhM e x - hhM e y| ≤ (1001/1000) * hhR x y ^ (e/2) * |x-y| :=
    le_trans h₀.2 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith : 1+e/2 ≤ 1001/1000) hh) (abs_nonneg _))
  have ha := pow_le_pow_left₀ (by positivity) hl 2
  have hb := pow_le_pow_left₀ (abs_nonneg _) hu 2
  rw [mul_pow,mul_pow,hex,sq_abs,sq_abs] at ha hb
  have hc := mul_nonneg (Real.rpow_nonneg hR e) (sq_nonneg (x-y))
  constructor
  · linarith only [ha,hc]
  · linarith only [hb,hc,hh_B_lower e x y he he1]

theorem hh_weighted_squares (a h u v w : ℝ) (hah : a+h=1) :
    a*h*(u-v)^2 ≤ a*(u-w)^2+h*(v-w)^2 := by
  have heq : (a+h)*(a*(u-w)^2+h*(v-w)^2) =
      a*h*(u-v)^2 + (a*(u-w)+h*(v-w))^2 := by ring
  rw [hah,one_mul] at heq
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) (le_of_eq heq.symm)

theorem hh_pair_cost (e a h u v w : ℝ) (he : 0 < e) (he1 : e ≤ 1/1000)
    (ha : 0 < a) (hh : 0 < h) (hah : a+h=1) :
    96/100 * a*h * hhR u v ^ e * (u-v)^2 ≤ a*hhB e u w+h*hhB e v w ∧
    96/100 * a*h * hhR u v ^ e * (u-v)^2 ≤ a*hhB e w u+h*hhB e w v := by
  have ht := mul_le_mul_of_nonneg_left (hh_M_distance e u v he he1).1 (mul_pos ha hh).le
  have hp := ht.trans (hh_weighted_squares a h (hhM e u) (hhM e v) (hhM e w) hah)
  have hn := mul_nonneg (mul_pos ha hh).le
    (mul_nonneg (Real.rpow_nonneg (hh_R_nonneg u v) e) (sq_nonneg (u-v)))
  constructor
  · have hl := mul_le_mul_of_nonneg_left (hh_M_distance e u w he he1).2 ha.le
    have hr := mul_le_mul_of_nonneg_left (hh_M_distance e v w he he1).2 hh.le
    linarith only [hn,hp,hl,hr]
  · have hl := mul_le_mul_of_nonneg_left (hh_M_distance e w u he he1).2 ha.le
    have hr := mul_le_mul_of_nonneg_left (hh_M_distance e w v he he1).2 hh.le
    linarith only [hn,hp,hl,hr]

theorem hh_compare_scales (e l d U H : ℝ) (he : 0 < e) (he1 : e ≤ 1/1000)
    (hl : 0 < l) (hd : 1 ≤ d) (hld : 5/4*l < 1+d) (hu : 0 ≤ U) (hh : 0 ≤ H)
    (heq : l*H ≤ 1000000*U) : l * H^e ≤ 84/100 * (1+d) * U^e := by
  have hx := Real.rpow_le_rpow (mul_nonneg hl.le hh) heq he.le
  rw [Real.mul_rpow hl.le hh, Real.mul_rpow (by norm_num) hu] at hx
  have hc : (1000000:ℝ)^e ≤ 1033/1000 :=
    le_trans (Real.rpow_le_rpow (by norm_num) (by norm_num : (1000000:ℝ) ≤ 2^32) he.le)
      (hh_scale_bounds e he he1).2
  have hk := hx.trans (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hu e))
  have hlp : l^(1-e) ≤ 4/5*(1+d) := by
    rcases le_total l 1 with hv | hv
    · exact (Real.rpow_le_one hl.le hv (by linarith : 0 ≤ 1-e)).trans (by linarith)
    · exact (Real.rpow_le_self_of_one_le hv (by linarith : 1-e ≤ 1)).trans (by linarith)
  have hmul := mul_le_mul hlp hk (mul_nonneg (Real.rpow_nonneg hl.le e)
    (Real.rpow_nonneg hh e)) (by linarith)
  rw [← mul_assoc, ← Real.rpow_add hl, sub_add_cancel, Real.rpow_one] at hmul
  linarith only [hmul, mul_nonneg (by linarith : 0 ≤ 1+d) (Real.rpow_nonneg hu e)]

theorem hh_quadratic_bound (A B C x y : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hc : C^2 ≤ 4*A*B) :
    C*x*y ≤ A*x^2+B*y^2 := by
  have hp := mul_le_mul_of_nonneg_right hc (mul_nonneg (sq_nonneg x) (sq_nonneg y))
  have hs : (C*x*y)^2 ≤ (A*x^2+B*y^2)^2 := by
    linarith only [hp,sq_nonneg (A*x^2-B*y^2)]
  exact le_of_sq_le_sq hs (by positivity)

theorem hh_mixed_bound (e l u v f g : ℝ) (he : 0 < e) (he1 : e ≤ 1/1000) (hl : 0 < l) :
    (2+e)*l*(hhF e f-hhF e g)*(u-v) ≤ 201/100*l*hhR f g^e*|f-g| * |u-v| := by
  have hr := Real.rpow_nonneg (hh_R_nonneg f g) e
  have h := le_abs_self ((2+e)*l*(hhF e f-hhF e g)*(u-v))
  rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < (2+e)*l)] at h
  have hk := (hh_F_bounds e f g he (by linarith)).2
  have hc : (2+e)*(1+e) ≤ 201/100 := by nlinarith
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _))
  refine (mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ (2+e)*l)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right hc (mul_nonneg (mul_nonneg hl.le hr) (abs_nonneg (f-g)))]

noncomputable def hh_mixed (e l d u v f g : ℝ) : ℝ :=
    95/100 * (l * hhR u v ^ e * (u-v)^2 + (1+d)*hhR f g ^ e * (f-g)^2)
      - (2+e)*l*(hhF e f-hhF e g)*(u-v)

theorem hh_mixed_nonneg (e l d u v f g : ℝ) (he : 0 < e) (he1 : e ≤ 1/1000)
    (hl : 0 < l) (hd : 1 ≤ d) (hld : 5/4*l < 1+d) (hok : l*hhR f g ≤ 1000000*hhR u v) :
    0 ≤ hh_mixed e l d u v f g := by
  have ht := hh_compare_scales e l d _ _ he he1 hl hd hld (hh_R_nonneg u v) (hh_R_nonneg f g) hok
  have hf := Real.rpow_nonneg (hh_R_nonneg f g) e
  have hu := Real.rpow_nonneg (hh_R_nonneg u v) e
  have hdp : 0 ≤ 1+d := by linarith
  have hm := mul_le_mul_of_nonneg_right ht (mul_nonneg hl.le hf)
  have hc : (201/100*l*hhR f g^e)^2 ≤
      4*(95/100*(1+d)*hhR f g^e)*(95/100*l*hhR u v^e) := by
    linarith only [hm,mul_nonneg (mul_nonneg hl.le hf) (mul_nonneg hdp hu)]
  have h := hh_quadratic_bound _ _ _ |f-g| |u-v| (by positivity) (by positivity) hc
  rw [sq_abs,sq_abs] at h
  unfold hh_mixed
  linarith only [h,hh_mixed_bound e l u v f g he he1 hl]

theorem hh_mixed_lower (e l d u v f g : ℝ) (he : 0 < e) (he1 : e ≤ 1/1000)
    (hl : 0 < l) (hd : 1 ≤ d) :
    -(8*l^2*hhR f g^e*hhR u v^2) ≤ hh_mixed e l d u v f g := by
  have hf := Real.rpow_nonneg (hh_R_nonneg f g) e
  have hu := Real.rpow_nonneg (hh_R_nonneg u v) e
  have hdp : 0 ≤ 1+d := by linarith
  have hc : (201/100*l*hhR f g^e)^2 ≤ 4*(95/100*(1+d)*hhR f g^e)*(2*l^2*hhR f g^e) := by
    have hn := mul_nonneg (sq_nonneg l) (sq_nonneg (hhR f g ^ e))
    linarith only [hn, mul_le_mul_of_nonneg_right hd hn]
  have h := hh_quadratic_bound _ _ _ |f-g| |u-v| (by positivity) (by positivity) hc
  rw [sq_abs,sq_abs] at h
  have hx : |u-v| ≤ 2*hhR u v := by
    unfold hhR
    linarith only [abs_sub u v, le_max_left |u| |v|, le_max_right |u| |v|]
  have hy := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at hy
  have hz := mul_le_mul_of_nonneg_left hy (mul_nonneg (sq_nonneg l) hf)
  unfold hh_mixed
  linarith only [h,hh_mixed_bound e l u v f g he he1 hl,hz,
    mul_nonneg (mul_nonneg hl.le hu) (sq_nonneg (u-v))]

/- The cost sums to p times the gap in the proposed inequality. -/

noncomputable def hh_cost (e b c d a h x u v t f g r : ℝ) : ℝ :=
  b * hhB e u r + c * hhB e v r + h * hhB e x f + a * hhB e x g +
    d * (a * hhB e t f + h * hhB e t g) - (2+e) * a * c * (hhF e f - hhF e g) * (u-v)

theorem hh_F_mul_self (e s : ℝ) (he : 0 < e) : hhF e s * s = |s| ^ (2 + e) := by
  rw [hh_power_split e s he, hhF, mul_assoc, sq]

theorem hh_norming_direction (e : ℝ) (he : 0 < e) (w : Fin 3 → ℝ) : ∃ q : Fin 3 → ℝ,
    hornichHlawkaLpThreeNorm (2 + e) q = 1 ∧
    hhF e (q 0) * w 0 + hhF e (q 1) * w 1 + hhF e (q 2) * w 2 =
      hornichHlawkaLpThreeNorm (2 + e) w := by
  obtain ⟨q,hq,hw⟩ := hh_unit_direction (2+e) (by linarith) w
  refine ⟨q,hq,?_⟩
  have key (i : Fin 3) : hhF e (q i) * w i = hornichHlawkaLpThreeNorm (2+e) w * |q i|^(2+e) := by
    rw [← hh_F_mul_self e _ he, mul_left_comm, hw i]
  rw [key 0, key 1, key 2, ← mul_add, ← mul_add, hh_unit_sum e he q hq, mul_one]

theorem hh_negative_total_cost (e b c d a h : ℝ) (he : 0 < e) (hc : 0 < c) (hcb : c ≤ b)
    (ha : a = b/(b+c)) (hh : h = c/(b+c)) (x u v : Fin 3 → ℝ)
    (hx : hornichHlawkaLpThreeNorm (2+e) x = 1) (hu : hornichHlawkaLpThreeNorm (2+e) u = 1)
    (hv : hornichHlawkaLpThreeNorm (2+e) v = 1)
    (ht : hornichHlawkaLpThreeNorm (2+e) (x+b•u+c•v) = d)
    (hviol : 1+b+c+d < hornichHlawkaLpThreeNorm (2+e) (x+b•u) +
      hornichHlawkaLpThreeNorm (2+e) (b•u+c•v) + hornichHlawkaLpThreeNorm (2+e) (c•v+x)) :
    ∃ t f g r : Fin 3 → ℝ, hornichHlawkaLpThreeNorm (2+e) t = 1 ∧
      hornichHlawkaLpThreeNorm (2+e) f = 1 ∧ hornichHlawkaLpThreeNorm (2+e) g = 1 ∧
      (∀ i, d*t i = x i + b*u i + c*v i) ∧
      (let C := fun i => hh_cost e b c d a h (x i) (u i) (v i) (t i) (f i) (g i) (r i)
       C 0 + C 1 + C 2 < 0) := by
  have hbc : 0 < b + c := by linarith
  have hp : (0:ℝ) < 2 + e := by linarith
  have hab : a * (b + c) = b := by rw [ha]; exact div_mul_cancel₀ b hbc.ne'
  have hah : a + h = 1 := by rw [ha, hh, ← add_div, div_self hbc.ne']
  have hhb : h * b = a * c := by rw [ha, hh]; ring
  obtain ⟨f, hf, hfN⟩ := hh_norming_direction e he (x + b • u)
  obtain ⟨g, hg, hgN⟩ := hh_norming_direction e he (c • v + x)
  obtain ⟨r, hr, hrN⟩ := hh_norming_direction e he (b • u + c • v)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hfN hgN hrN
  obtain ⟨t, htu, hT⟩ := hh_unit_direction (2+e) hp (x+b•u+c•v)
  rw [ht] at hT
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hT
  refine ⟨t, f, g, r, htu, hf, hg, hT, ?_⟩
  have Ex := hh_unit_sum e he x hx
  have Eu := hh_unit_sum e he u hu
  have Ev := hh_unit_sum e he v hv
  have Et := hh_unit_sum e he t htu
  have Ef := hh_unit_sum e he f hf
  have Eg := hh_unit_sum e he g hg
  have Er := hh_unit_sum e he r hr
  have dual (q : Fin 3 → ℝ) (hq : hornichHlawkaLpThreeNorm (2+e) q = 1) :
      hhF e (q 0) * q 0 + hhF e (q 1) * q 1 + hhF e (q 2) * q 2 = 1 := by
    simp only [hh_F_mul_self e _ he]
    exact hh_unit_sum e he q hq
  have hneg : (2 + e) * (1 + b + c + d - hornichHlawkaLpThreeNorm (2+e) (x+b•u)
      - hornichHlawkaLpThreeNorm (2+e) (b•u+c•v) - hornichHlawkaLpThreeNorm (2+e) (c•v+x)) < 0 :=
    mul_neg_of_pos_of_neg hp (by linarith)
  dsimp only
  unfold hh_cost hhB
  refine Eq.trans_lt ?_ hneg
  linear_combination b * Eu + c * Ev + (h + a) * Ex + (d*a + d*h) * Et + (-h - d*a) * Ef
    + (-a - d*h) * Eg + (-b - c) * Er
    + (2+e)*(h + d*a) * dual f hf + (2+e)*(a + d*h) * dual g hg + (2+e)*(b + c) * dual r hr
    + (-(2+e)*a*hhF e (f 0) - (2+e)*h*hhF e (g 0)) * hT 0
    + (-(2+e)*a*hhF e (f 1) - (2+e)*h*hhF e (g 1)) * hT 1
    + (-(2+e)*a*hhF e (f 2) - (2+e)*h*hhF e (g 2)) * hT 2
    - (2+e) * hfN - (2+e) * hgN - (2+e) * hrN
    + ((2+e)*(1+d) - (2+e)*(hhF e (f 0) * x 0 + hhF e (f 1) * x 1 + hhF e (f 2) * x 2)
      - (2+e)*(hhF e (g 0) * x 0 + hhF e (g 1) * x 1 + hhF e (g 2) * x 2)
      - (2+e)*c*(hhF e (g 0) * v 0 + hhF e (g 1) * v 1 + hhF e (g 2) * v 2)) * hah
    + (-(2+e)*(hhF e (f 0) * u 0 + hhF e (f 1) * u 1 + hhF e (f 2) * u 2)) * hab
    + (-(2+e)*(hhF e (g 0) * u 0 + hhF e (g 1) * u 1 + hhF e (g 2) * u 2)) * hhb

/- A coordinate where both u and v are tiny may contribute a negative mixed term.
   We reserve part of each nonnegative tangent error to cover that loss. -/

noncomputable def hh_reserve (e l x u v t f g : ℝ) : ℝ :=
  (l * hhR u v ^ e * (u-v)^2 + hhB e x f + hhB e x g + hhB e t f + hhB e t g) / 100

theorem hh_B_nonneg (e x y : ℝ) (he : 0 < e) : 0 ≤ hhB e x y := by
  exact le_trans (by positivity) (hh_tangent_error e x y he)

theorem hh_rpow_lower (e c r : ℝ) (he : 0 < e) (he1 : e ≤ 1) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hR : c ≤ r) : c ≤ r ^ e := by
  exact (Real.self_le_rpow_of_le_one hc hc1 he1).trans (Real.rpow_le_rpow hc hR he.le)

theorem hh_cubic_gap (e x y s : ℝ) (he : 0 < e) (he1 : e ≤ 1/1000) (hs : 0 ≤ s) (hs1 : s ≤ 2)
    (hxy : s ≤ |x-y|) : 49/100 * s^3 ≤ hhB e x y := by
  have hR : s/2 ≤ hhR x y := by
    have h1 := abs_sub x y
    have h2 := le_max_left |x| |y|
    have h3 := le_max_right |x| |y|
    unfold hhR
    linarith
  have hRe := hh_rpow_lower e (s/2) (hhR x y) he (by linarith) (by linarith) (by linarith) hR
  have hsq : s^2 ≤ (x-y)^2 := by
    have h := pow_le_pow_left₀ hs hxy 2
    rwa [sq_abs] at h
  have hb := hh_B_lower e x y he he1
  have h1 : 98/100 * (s/2) * s^2 ≤ 98/100 * hhR x y ^ e * (x-y)^2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hRe (by norm_num)) hsq (sq_nonneg _)
      (mul_nonneg (by norm_num) (Real.rpow_nonneg (hh_R_nonneg x y) e))
  linarith

theorem hh_scaled_gap (e y k H s : ℝ) (he : 0 < e) (he1 : e ≤ 1/1000) (hH : |k| = H) (hs : 0 ≤ s)
    (hyk : s ≤ |y-k|) : 98/100 * H^e * s^2 ≤ hhB e y k := by
  have hR : H ≤ hhR y k := by rw [← hH]; exact le_max_right _ _
  have hRe := Real.rpow_le_rpow (by rw [← hH]; exact abs_nonneg k) hR he.le
  have hsq : s^2 ≤ (y-k)^2 := by
    have h := pow_le_pow_left₀ hs hyk 2
    rwa [sq_abs] at h
  have hb := hh_B_lower e y k he he1
  have h1 : 98/100 * H^e * s^2 ≤ 98/100 * hhR y k ^ e * (y-k)^2 :=
    mul_le_mul (mul_le_mul_of_nonneg_left hRe (by norm_num)) hsq (sq_nonneg _)
      (mul_nonneg (by norm_num) (Real.rpow_nonneg (hh_R_nonneg y k) e))
  linarith

theorem hh_separated_coordinate (e l a h d x u v t k H : ℝ) (he : 0 < e) (he1 : e ≤ 1/1000) (hl : 0 < l)
    (hl2 : l ≤ 2) (ha : 0 < a) (hh : 0 < h) (hah : a+h=1) (ht : d*t = x + a*l*u + h*l*v)
    (hlarge : l/8 ≤ d-1) (hH : |k| = H) (htiny : 1000000 * hhR u v < l * H) :
    98/100 * H^e * (l*H/64)^2 ≤ hhB e x k + hhB e t k := by
  have hH0 : 0 ≤ H := by rw [← hH]; exact abs_nonneg k
  have hU0 := hh_R_nonneg u v
  have hP : 0 < l*H := by linarith
  have bx := hh_B_nonneg e x k he
  have bt := hh_B_nonneg e t k he
  have hHe := Real.rpow_nonneg hH0 e
  by_cases hx : l*H/64 ≤ |x-k|
  · have := hh_scaled_gap e x k H (l*H/64) he he1 hH (by positivity) hx
    linarith
  by_cases htk : l*H/64 ≤ |t-k|
  · have := hh_scaled_gap e t k H (l*H/64) he he1 hH (by positivity) htk
    linarith
  exfalso
  rw [not_le] at hx htk
  have hw : |a*u + h*v| ≤ hhR u v := by
    have h1 := abs_add_le (a*u) (h*v)
    rw [abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hh] at h1
    have h2 := mul_le_mul_of_nonneg_left (le_max_left |u| |v|) ha.le
    have h3 := mul_le_mul_of_nonneg_left (le_max_right |u| |v|) hh.le
    have h4 : a * max |u| |v| + h * max |u| |v| = max |u| |v| := by
      rw [← add_mul, hah, one_mul]
    unfold hhR
    linarith
  have hPH : l*H ≤ 2*H := mul_le_mul_of_nonneg_right hl2 hH0
  have htH : H/2 ≤ |t| := by
    have h1 := abs_sub_abs_le_abs_sub k t
    rw [abs_sub_comm k t, hH] at h1
    linarith
  have hlow : l*H/16 ≤ (d-1)*|t| := by
    have h1 := mul_le_mul_of_nonneg_right hlarge (abs_nonneg t)
    have h2 := mul_le_mul_of_nonneg_left htH (by linarith : (0:ℝ) ≤ l/8)
    linarith
  have heq : (d-1)*t = (x-t) + l*(a*u+h*v) := by linear_combination ht
  have hup : (d-1)*|t| ≤ |x-t| + l*hhR u v := by
    have h1 := abs_add_le (x-t) (l*(a*u+h*v))
    rw [← heq, abs_mul, abs_mul, abs_of_nonneg (by linarith : (0:ℝ) ≤ d-1), abs_of_pos hl] at h1
    have h2 := mul_le_mul_of_nonneg_left hw hl.le
    linarith
  have hxt : |x-t| ≤ |x-k| + |k-t| := abs_sub_le x k t
  rw [abs_sub_comm k t] at hxt
  have hlU : 1000000 * (l*hhR u v) ≤ 2*(l*H) := by
    have h1 := mul_le_mul_of_nonneg_left htiny.le hl.le
    have h2 := mul_le_mul_of_nonneg_right hl2 hP.le
    nlinarith
  linarith

theorem hh_surplus (e l a h d x u v t f g : ℝ) (he : 0 < e) (he1 : e ≤ 1/1000)
    (hl : 0 < l) (hl2 : l ≤ 2) (ha : 0 < a) (hh : 0 < h) (hah : a+h=1) (hd : 1 ≤ d)
    (ht : d*t = x + a*l*u + h*l*v) (ht1 : |t| ≤ 1) (hsmall : d-1 < l/8) (hu : 1/3 ≤ |u|) :
    l^3 / 100000000 ≤ hh_reserve e l x u v t f g := by
  unfold hh_reserve
  have b1 := hh_B_nonneg e x f he
  have b2 := hh_B_nonneg e x g he
  have b3 := hh_B_nonneg e t f he
  have b4 := hh_B_nonneg e t g he
  have hR0 := Real.rpow_nonneg (hh_R_nonneg u v) e
  have hT0 : 0 ≤ l * hhR u v ^ e * (u-v)^2 := mul_nonneg (mul_nonneg hl.le hR0) (sq_nonneg _)
  have hl3 : l^3 ≤ 4*l := by
    have hl4 : l^2 ≤ 4 := by nlinarith
    have h1 := mul_le_mul_of_nonneg_left hl4 hl.le
    linarith
  by_cases huv : 1/8 ≤ |u-v|
  · have hR : 1/3 ≤ hhR u v ^ e := hh_rpow_lower e (1/3) (hhR u v) he (by linarith) (by norm_num)
      (by norm_num) (hu.trans (le_max_left _ _))
    have hsq : (1/8:ℝ)^2 ≤ (u-v)^2 := by
      have h := pow_le_pow_left₀ (by norm_num) huv 2
      rwa [sq_abs] at h
    have h1 : l * (1/3) * (1/8)^2 ≤ l * hhR u v ^ e * (u-v)^2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hR hl.le) hsq (by norm_num) (mul_nonneg hl.le hR0)
    linarith
  rw [not_le] at huv
  have hw : 5/24 ≤ |a*u + h*v| := by
    have e1 : a*u + h*v = u - h*(u-v) := by linear_combination u * hah
    rw [e1]
    have h1 := abs_sub_abs_le_abs_sub u (h*(u-v))
    rw [abs_mul, abs_of_pos hh] at h1
    have h2 : h*|u-v| ≤ |u-v| := mul_le_of_le_one_left (abs_nonneg _) (by linarith)
    linarith
  have heq : l*(a*u + h*v) - (d-1)*t = t - x := by linear_combination (-1:ℝ) * ht
  have hxt : l/12 ≤ |t-x| := by
    have h1 := abs_sub_abs_le_abs_sub (l*(a*u + h*v)) ((d-1)*t)
    rw [heq, abs_mul, abs_mul, abs_of_pos hl, abs_of_nonneg (by linarith : (0:ℝ) ≤ d-1)] at h1
    have h2 := mul_le_mul_of_nonneg_left hw hl.le
    have h3 := mul_le_mul_of_nonneg_left ht1 (by linarith : (0:ℝ) ≤ d-1)
    linarith
  have htri : |t-x| ≤ |t-f| + |f-x| := abs_sub_le t f x
  rw [abs_sub_comm f x] at htri
  by_cases hxf : l/24 ≤ |x-f|
  · have := hh_cubic_gap e x f (l/24) he he1 (by positivity) (by linarith) hxf
    linarith
  · have := hh_cubic_gap e t f (l/24) he he1 (by positivity) (by linarith) (by linarith)
    linarith

theorem hh_tiny_coordinate (e l a h d x u v t f g : ℝ) (he : 0 < e) (he1 : e ≤ 1/1000)
    (hl : 0 < l) (hl2 : l ≤ 2) (ha : 0 < a) (hh : 0 < h) (hah : a+h=1)
    (ht : d*t = x + a*l*u + h*l*v) (hlarge : l/8 ≤ d-1) (htiny : 1000000 * hhR u v < l * hhR f g) :
    8*l^2*(hhR f g)^e*(hhR u v)^2 ≤ hh_reserve e l x u v t f g := by
  unfold hh_reserve
  have b1 := hh_B_nonneg e x f he
  have b2 := hh_B_nonneg e x g he
  have b3 := hh_B_nonneg e t f he
  have b4 := hh_B_nonneg e t g he
  have hR0 := Real.rpow_nonneg (hh_R_nonneg u v) e
  have hT0 : 0 ≤ l * hhR u v ^ e * (u-v)^2 := mul_nonneg (mul_nonneg hl.le hR0) (sq_nonneg _)
  have key : 98/100 * hhR f g ^ e * (l * hhR f g/64)^2 ≤ hhB e x f + hhB e t f ∨
      98/100 * hhR f g ^ e * (l * hhR f g/64)^2 ≤ hhB e x g + hhB e t g := by
    rcases le_total |g| |f| with hfg | hfg
    · left
      exact hh_separated_coordinate e l a h d x u v t f (hhR f g) he he1 hl hl2 ha hh hah ht hlarge
        (by rw [hhR, max_eq_left hfg]) htiny
    · right
      exact hh_separated_coordinate e l a h d x u v t g (hhR f g) he he1 hl hl2 ha hh hah ht hlarge
        (by rw [hhR, max_eq_right hfg]) htiny
  have hU0 := hh_R_nonneg u v
  have hH0 := hh_R_nonneg f g
  have hHe := Real.rpow_nonneg hH0 e
  have hU1 : hhR u v ≤ l * hhR f g / 1000000 := by linarith
  have hU2 : hhR u v ^ 2 ≤ (l * hhR f g / 1000000)^2 := pow_le_pow_left₀ hU0 hU1 2
  have hl4 : l^2 ≤ 4 := by nlinarith
  have hm : l^2 * hhR u v ^ 2 ≤ l^2 * (l * hhR f g / 1000000)^2 :=
    mul_le_mul_of_nonneg_left hU2 (sq_nonneg l)
  have hm2 : l^2 * (l * hhR f g)^2 ≤ 4 * (l * hhR f g)^2 := mul_le_mul_of_nonneg_right hl4 (sq_nonneg _)
  have hm3 : l^2 * hhR u v ^ 2 ≤ 4 * (l * hhR f g)^2 / 1000000000000 := by
    have : l^2 * (l * hhR f g / 1000000)^2 = l^2 * (l * hhR f g)^2 / 1000000000000 := by ring
    rw [this] at hm
    linarith
  have hfin := mul_le_mul_of_nonneg_left hm3 hHe
  have hM : 0 ≤ hhR f g ^ e * (l * hhR f g)^2 := mul_nonneg hHe (sq_nonneg _)
  rcases key with k | k <;> linarith

theorem hh_reserve_nonneg (e l x u v t f g : ℝ) (he : 0 < e) (hl : 0 < l) :
    0 ≤ hh_reserve e l x u v t f g := by
  have hu := Real.rpow_nonneg (hh_R_nonneg u v) e
  have h₀ := hh_B_nonneg e x f he
  have h₁ := hh_B_nonneg e x g he
  have h₂ := hh_B_nonneg e t f he
  have h₃ := hh_B_nonneg e t g he
  unfold hh_reserve
  positivity

theorem hh_split_weight (a h A B : ℝ) (ha : 0 < a) (hh : 0 < h) (hah : a+h=1)
    (hA : 0 ≤ A) (hB : 0 ≤ B) : a*h*(A+B) ≤ a*A+h*B := by
  have hl := mul_le_mul_of_nonneg_right (by linarith : h ≤ 1) (mul_nonneg ha.le hA)
  have hr := mul_le_mul_of_nonneg_right (by linarith : a ≤ 1) (mul_nonneg hh.le hB)
  linarith only [hl,hr]

theorem hh_cost_lower (e l a h d x u v t f g r : ℝ) (he : 0 < e) (he1 : e ≤ 1/1000)
    (hl : 0 < l) (ha : 0 < a) (hh : 0 < h) (hah : a+h=1) (hd : 1 ≤ d) :
    a*h*(hh_reserve e l x u v t f g + hh_mixed e l d u v f g) ≤
      hh_cost e (a*l) (h*l) d a h x u v t f g r := by
  have hd0 : 0 ≤ d := by linarith
  have hh₁ : h+a=1 := by linarith
  have hu := mul_le_mul_of_nonneg_left (hh_pair_cost e a h u v r he he1 ha hh hah).1 hl.le
  have hx := (hh_pair_cost e h a f g x he he1 hh ha hh₁).2
  have ht := mul_le_mul_of_nonneg_left (hh_pair_cost e a h f g t he he1 ha hh hah).2 hd0
  have hx' := hh_split_weight h a _ _ hh ha hh₁ (hh_B_nonneg e x f he) (hh_B_nonneg e x g he)
  have ht' := hh_split_weight a h _ _ ha hh hah (hh_B_nonneg e t f he) (hh_B_nonneg e t g he)
  have ht'' := ht'.trans (le_mul_of_one_le_left (add_nonneg (mul_nonneg ha.le (hh_B_nonneg e t f he))
    (mul_nonneg hh.le (hh_B_nonneg e t g he))) hd)
  have hp := mul_nonneg (mul_pos ha hh).le (mul_nonneg (add_nonneg zero_le_one hd0)
    (mul_nonneg (Real.rpow_nonneg (hh_R_nonneg f g) e) (sq_nonneg (f-g))))
  unfold hh_cost hh_reserve hh_mixed
  linarith only [hu,hx,ht,hx',ht'',hp]

theorem hh_tiny_error (e l H U : ℝ) (he : 0 < e) (hl : 0 < l) (hl2 : l ≤ 2)
    (hH : 0 ≤ H) (hH1 : H ≤ 1) (hU : 0 ≤ U) (hbad : 1000000 * U < l * H) :
    8*l^2*H^e*U^2 ≤ l^3/1000000000 := by
  have hh := Real.rpow_le_one hH hH1 he.le
  have hu : U ≤ l/1000000 := by linarith only [hbad,mul_le_mul_of_nonneg_left hH1 hl.le]
  have hs := pow_le_pow_left₀ hU hu 2
  have h₁ := mul_le_mul_of_nonneg_right hh (mul_nonneg (sq_nonneg l) (sq_nonneg U))
  have h₂ := mul_le_mul_of_nonneg_left hs (sq_nonneg l)
  have h₃ := mul_le_mul_of_nonneg_left hl2 (pow_nonneg hl.le 3)
  linarith only [h₁,h₂,h₃,pow_nonneg hl.le 3]

theorem hh_coordinate_bound (e l a h d x u v t f g r : ℝ) (he : 0 < e) (he1 : e ≤ 1/1000)
    (hl : 0 < l) (hl2 : l ≤ 2) (ha : 0 < a) (hh : 0 < h) (hah : a+h=1) (hd : 1 ≤ d)
    (hld : 5/4*l < 1+d) (hf : |f| ≤ 1) (hg : |g| ≤ 1) :
    a*h*(hh_reserve e l x u v t f g - l^3/1000000000) ≤
      hh_cost e (a*l) (h*l) d a h x u v t f g r := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (mul_pos ha hh).le)
    (hh_cost_lower e l a h d x u v t f g r he he1 hl ha hh hah hd)
  rcases le_or_gt (l*hhR f g) (1000000*hhR u v) with hok|hbad
  · linarith only [hh_mixed_nonneg e l d u v f g he he1 hl hd hld hok, pow_nonneg hl.le 3]
  · have hx := hh_tiny_error e l _ _ he hl hl2 (hh_R_nonneg f g) (max_le hf hg) (hh_R_nonneg u v) hbad
    linarith only [hh_mixed_lower e l d u v f g he he1 hl hd,hx]

/- If d is close to 1, a large coordinate of the unit vector u supplies more
   than the combined loss of all three coordinates. Otherwise each cost is ≥ 0. -/

theorem hh_cover_three_losses (l a h : ℝ) (ha : 0 < a) (hh : 0 < h)
    (C res : Fin 3 → ℝ) (hn : ∀ i, 0 ≤ res i)
    (h0 : a*h*(res 0 - l^3/1000000000) ≤ C 0)
    (h1 : a*h*(res 1 - l^3/1000000000) ≤ C 1)
    (h2 : a*h*(res 2 - l^3/1000000000) ≤ C 2)
    (hs : l^3/100000000 ≤ res 0 ∨ l^3/100000000 ≤ res 1 ∨ l^3/100000000 ≤ res 2) :
    0 ≤ C 0 + C 1 + C 2 := by
  have hu : 0 ≤ (res 0-l^3/1000000000) + (res 1-l^3/1000000000) + (res 2-l^3/1000000000) := by
    rcases hs with h'|h'|h' <;> linarith only [h',hn 0,hn 1,hn 2]
  have hl' := mul_nonneg (mul_pos ha hh).le hu
  linarith only [hl',h0,h1,h2]

theorem hh_total_cost_nonneg (e l a h d : ℝ) (he : 0 < e) (he1 : e ≤ 1/1000)
    (hl : 0 < l) (hl2 : l ≤ 2) (ha : 0 < a) (hh : 0 < h) (hah : a+h=1) (hd : 1 ≤ d)
    (hld : 5/4*l < 1+d) (x u v t f g r : Fin 3 → ℝ)
    (hu : hornichHlawkaLpThreeNorm (2+e) u = 1)
    (ht : hornichHlawkaLpThreeNorm (2+e) t = 1)
    (hf : hornichHlawkaLpThreeNorm (2+e) f = 1)
    (hg : hornichHlawkaLpThreeNorm (2+e) g = 1)
    (hrel : ∀ i, d*t i = x i + a*l*u i + h*l*v i) :
    let C := fun i => hh_cost e (a*l) (h*l) d a h (x i) (u i) (v i) (t i) (f i) (g i) (r i)
    0 ≤ C 0+C 1+C 2 := by
  intro C
  let res := fun i => hh_reserve e l (x i) (u i) (v i) (t i) (f i) (g i)
  have nn (i : Fin 3) : 0 ≤ res i := hh_reserve_nonneg _ _ _ _ _ _ _ _ he hl
  rcases le_or_gt (l/8) (d-1) with hlarge|hsmall
  · have good (i : Fin 3) : 0 ≤ C i := by
      refine le_trans (mul_nonneg (mul_pos ha hh).le ?_)
        (hh_cost_lower e l a h d (x i) (u i) (v i) (t i) (f i) (g i) (r i) he he1 hl ha hh hah hd)
      rcases le_or_gt (l*hhR (f i) (g i)) (1000000*hhR (u i) (v i)) with hok|hbad
      · exact add_nonneg (nn i) (hh_mixed_nonneg e l d (u i) (v i) (f i) (g i) he he1 hl hd hld hok)
      · have hcover := hh_tiny_coordinate e l a h d (x i) (u i) (v i) (t i) (f i) (g i)
          he he1 hl hl2 ha hh hah (hrel i) hlarge hbad
        have hbound := hh_mixed_lower e l d (u i) (v i) (f i) (g i) he he1 hl hd
        linarith only [hcover,hbound]
    exact add_nonneg (add_nonneg (good 0) (good 1)) (good 2)
  · obtain ⟨ht0,ht1,ht2⟩ := (hh_unit_coordinates e he t ht).1
    obtain ⟨hf0,hf1,hf2⟩ := (hh_unit_coordinates e he f hf).1
    obtain ⟨hg0,hg1,hg2⟩ := (hh_unit_coordinates e he g hg).1
    have pay (i : Fin 3) (hti : |t i| ≤ 1) (hui : 1/3 ≤ |u i|) : l^3/100000000 ≤ res i :=
      hh_surplus e l a h d (x i) (u i) (v i) (t i) (f i) (g i)
        he he1 hl hl2 ha hh hah hd (hrel i) hti hsmall hui
    have co (i : Fin 3) (hfi : |f i| ≤ 1) (hgi : |g i| ≤ 1) :
        a*h*(res i-l^3/1000000000) ≤ C i :=
      hh_coordinate_bound e l a h d (x i) (u i) (v i) (t i) (f i) (g i) (r i)
        he he1 hl hl2 ha hh hah hd hld hfi hgi
    apply hh_cover_three_losses l a h ha hh C res nn (co 0 hf0 hg0) (co 1 hf1 hg1) (co 2 hf2 hg2)
    rcases (hh_unit_coordinates e he u hu).2 with h0|h1|h2
    · exact Or.inl (pay 0 ht0 h0)
    · exact Or.inr (Or.inl (pay 1 ht1 h1))
    · exact Or.inr (Or.inr (pay 2 ht2 h2))

theorem hh_valid_add (e : ℝ) (he : 0 < e) (he1 : e ≤ 1/1000) :
    hornichHlawkaOnRealTriples (hornichHlawkaLpThreeNorm (2+e)) := by
  by_contra hbad
  have hp : 2 < 2+e := by linarith
  have hp0 : 0 < 2+e := by linarith
  obtain ⟨x,u,v,b,c,hx,hu,hv,hc,hcb,hb,hd,hviol⟩ := hh_normalize_violation _ hp hbad
  let d := hornichHlawkaLpThreeNorm (2+e) (x+b•u+c•v)
  let l := b+c
  let a := b/l
  let h := c/l
  have hb0 : 0 < b := lt_of_lt_of_le hc hcb
  have hl : 0 < l := add_pos hb0 hc
  have hl2 : l ≤ 2 := by unfold l; linarith only [hcb,hb]
  have ha : 0 < a := div_pos hb0 hl
  have hh : 0 < h := div_pos hc hl
  have hah : a+h=1 := by unfold a h; rw [← add_div, div_self hl.ne']
  have hab : a*l=b := div_mul_cancel₀ b hl.ne'
  have hhc : h*l=c := div_mul_cancel₀ c hl.ne'
  have hy : hornichHlawkaLpThreeNorm (2+e) (b•u) = b := by
    rw [hh_norm_smul _ hp0,abs_of_pos hb0,hu,mul_one]
  have hz : hornichHlawkaLpThreeNorm (2+e) (c•v) = c := by
    rw [hh_norm_smul _ hp0,abs_of_pos hc,hv,mul_one]
  have hld : 5/4*l < 1+d := hh_length_separation e b c d he he1 hc hcb hb hd
    x (b•u) (c•v) hx hy hz rfl hviol
  obtain ⟨t,f,g,r,ht,hf,hg,hrel,hcost⟩ := hh_negative_total_cost e b c d a h he hc hcb rfl rfl
    x u v hx hu hv rfl hviol
  have hpos := hh_total_cost_nonneg e l a h d he he1 hl hl2 ha hh hah hd hld x u v t f g r hu ht hf hg
    (by rw [hab,hhc]; exact hrel)
  rw [hab,hhc] at hpos
  exact not_lt_of_ge hpos hcost

theorem hh_near_two (p : ℝ) (hp : 2 < p) (hpu : p ≤ 2 + 1/1000) :
    hornichHlawkaOnRealTriples (hornichHlawkaLpThreeNorm p) := by
  have h := hh_valid_add (p-2) (by linarith) (by linarith)
  rwa [show 2 + (p-2) = p by ring] at h

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  exact h.1 (2001/1000) (by norm_num) (hh_near_two _ (by norm_num) (by norm_num))
