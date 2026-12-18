/- Disproof of the dark-port unfairness-witness question for mixtures of identical copies
   (Hertz, Lupu-Gladstein, Heshami and Goldberg, arXiv:2501.02047v1, Conjecture 19, (B4)).

   Witness: a single mixture component, two identical copies of
   rho = (3/4)|1><1| + (1/4)|2><2|. The dark-port photon-number distribution is
   p = (57, 6, 44, 18, 3)/128 for d = 0, ..., 4 and zero afterwards. At parameter = -1 the
   three sums are 80/128, -40/128 and 16/128, and (-40)^2 > 80 * 16.

   Credit: the TrureTuring research note
   Problems/hertz-lupu-gladstein-heshami-goldberg-2025-loss-purity-log-convexity.md
   at commit 5f1bb01d92f79c036c93b564d2a7931573620ef4 (The Omega Institute, Apache-2.0)
   uses this state against the related loss-purity conjecture and argues that
   Conjecture 19 fails for two identical copies. This file checks such a witness in Lean. -/
import Target

/-- The target's beam-splitter amplitude, written out. -/
noncomputable def DarkPort.amp (u v : ℕ → ℂ) (light dark : ℕ) : ℂ :=
  let normalization :=
    Real.sqrt ((2 : ℝ) ^ (light + dark) *
      (Nat.factorial light : ℝ) * (Nat.factorial dark : ℝ))
  (Finset.sum (Finset.range (light + 1)) (fun r =>
    Finset.sum (Finset.range (dark + 1)) (fun s =>
      let firstMode := r + s
      let secondMode := light + dark - firstMode
      let coefficient : ℝ :=
        (-1 : ℝ) ^ (dark - s) * (Nat.choose light r : ℝ) *
          (Nat.choose dark s : ℝ) *
          Real.sqrt ((Nat.factorial firstMode : ℝ) * (Nat.factorial secondMode : ℝ))
      Complex.ofReal coefficient * u firstMode * v secondMode))) / Complex.ofReal normalization

/-- The Fock basis vector with `m` photons. -/
noncomputable def DarkPort.e (m : ℕ) : ℕ → ℂ := fun k => if k = m then 1 else 0

/-- The signed binomial count that survives in the amplitude of two Fock vectors. -/
noncomputable def DarkPort.K (l d n : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (l + 1), ∑ s ∈ Finset.range (d + 1),
    if r + s = n then (-1 : ℝ) ^ (d - s) * (l.choose r : ℝ) * (d.choose s : ℝ) else 0

theorem DarkPort.amp_e (n₁ n₂ l d : ℕ) :
    DarkPort.amp (DarkPort.e n₁) (DarkPort.e n₂) l d =
      if l + d = n₁ + n₂ then
        Complex.ofReal (Real.sqrt ((n₁.factorial : ℝ) * (n₂.factorial : ℝ)) * DarkPort.K l d n₁ /
          Real.sqrt ((2 : ℝ) ^ (l + d) * (l.factorial : ℝ) * (d.factorial : ℝ)))
      else 0 := by
  unfold DarkPort.amp
  dsimp only
  split_ifs with hN
  · rw [Complex.ofReal_div]
    congr 1
    rw [Complex.ofReal_mul, DarkPort.K, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hr' := Finset.mem_range.mp hr
    have hs' := Finset.mem_range.mp hs
    by_cases hrs : r + s = n₁
    · have h2 : l + d - n₁ = n₂ := by omega
      simp only [DarkPort.e, hrs, h2, ite_true, mul_one]
      push_cast
      ring
    · simp [DarkPort.e, hrs]
  · rw [div_eq_zero_iff]
    left
    refine Finset.sum_eq_zero fun r hr => Finset.sum_eq_zero fun s hs => ?_
    have hr' := Finset.mem_range.mp hr
    have hs' := Finset.mem_range.mp hs
    by_cases hrs : r + s = n₁
    · have h2 : l + d - (r + s) ≠ n₂ := by omega
      simp [DarkPort.e, h2]
    · simp [DarkPort.e, hrs]

theorem DarkPort.normSq_amp_e (n₁ n₂ l d : ℕ) :
    ‖DarkPort.amp (DarkPort.e n₁) (DarkPort.e n₂) l d‖ ^ 2 =
      if l + d = n₁ + n₂ then
        (n₁.factorial : ℝ) * (n₂.factorial : ℝ) * DarkPort.K l d n₁ ^ 2 /
          ((2 : ℝ) ^ (l + d) * (l.factorial : ℝ) * (d.factorial : ℝ))
      else 0 := by
  rw [DarkPort.amp_e]
  split_ifs
  · rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, mul_pow,
      Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  · simp

/-- Mixture weights: one component. -/
noncomputable def DarkPort.mixture : ℕ → ℝ := fun i => if i = 0 then 1 else 0

/-- State weights 3/4 and 1/4. -/
noncomputable def DarkPort.weights : ℕ → ℕ → ℝ :=
  fun _ a => if a = 0 then 3 / 4 else if a = 1 then 1 / 4 else 0

/-- Photon number of the `a`-th pure state: 1 for `a = 0`, 2 for `a = 1`. -/
def DarkPort.level (a : ℕ) : ℕ := if a = 1 then 2 else 1

noncomputable def DarkPort.vectors : ℕ → ℕ → ℕ → ℂ := fun _ a => DarkPort.e (DarkPort.level a)

noncomputable def DarkPort.prob (dark : ℕ) : ℝ :=
  tsum (fun light : ℕ =>
    tsum (fun i : ℕ => DarkPort.mixture i *
      tsum (fun a : ℕ => DarkPort.weights i a *
        tsum (fun b : ℕ => DarkPort.weights i b *
          ‖DarkPort.amp (DarkPort.vectors i a) (DarkPort.vectors i b) light dark‖ ^ 2))))

noncomputable def DarkPort.term (l d a b : ℕ) : ℝ :=
  DarkPort.weights 0 a * (DarkPort.weights 0 b *
    ‖DarkPort.amp (DarkPort.e (DarkPort.level a)) (DarkPort.e (DarkPort.level b)) l d‖ ^ 2)

theorem DarkPort.level_le (a : ℕ) : DarkPort.level a ≤ 2 := by
  unfold DarkPort.level; split_ifs <;> omega

theorem DarkPort.prob_eq (d : ℕ) :
    DarkPort.prob d = ∑ l ∈ Finset.range 5, ∑ a ∈ Finset.range 2, ∑ b ∈ Finset.range 2,
      DarkPort.term l d a b := by
  have inner (i a l : ℕ) :
      (∑' b : ℕ, DarkPort.weights i b *
          ‖DarkPort.amp (DarkPort.vectors i a) (DarkPort.vectors i b) l d‖ ^ 2) =
        ∑ b ∈ Finset.range 2, DarkPort.weights i b *
          ‖DarkPort.amp (DarkPort.vectors i a) (DarkPort.vectors i b) l d‖ ^ 2 := by
    refine tsum_eq_sum fun b hb => ?_
    have hb2 : 2 ≤ b := by simp at hb; omega
    simp [DarkPort.weights, show b ≠ 0 by omega, show b ≠ 1 by omega]
  have middle (i l : ℕ) :
      (∑' a : ℕ, DarkPort.weights i a * ∑ b ∈ Finset.range 2, DarkPort.weights i b *
          ‖DarkPort.amp (DarkPort.vectors i a) (DarkPort.vectors i b) l d‖ ^ 2) =
        ∑ a ∈ Finset.range 2, DarkPort.weights i a * ∑ b ∈ Finset.range 2, DarkPort.weights i b *
          ‖DarkPort.amp (DarkPort.vectors i a) (DarkPort.vectors i b) l d‖ ^ 2 := by
    refine tsum_eq_sum fun a ha => ?_
    have ha2 : 2 ≤ a := by simp at ha; omega
    simp [DarkPort.weights, show a ≠ 0 by omega, show a ≠ 1 by omega]
  have outer (l : ℕ) :
      (∑' i : ℕ, DarkPort.mixture i * ∑ a ∈ Finset.range 2, DarkPort.weights i a *
          ∑ b ∈ Finset.range 2, DarkPort.weights i b *
            ‖DarkPort.amp (DarkPort.vectors i a) (DarkPort.vectors i b) l d‖ ^ 2) =
        ∑ a ∈ Finset.range 2, ∑ b ∈ Finset.range 2, DarkPort.term l d a b := by
    rw [tsum_eq_single 0 (fun i hi => by simp [DarkPort.mixture, hi])]
    simp [DarkPort.mixture, DarkPort.term, DarkPort.vectors, Finset.mul_sum]
  unfold DarkPort.prob
  simp only [inner, middle, outer]
  refine tsum_eq_sum fun l hl => ?_
  have hl5 : 5 ≤ l := by simp at hl; omega
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  have ha := DarkPort.level_le a
  have hb := DarkPort.level_le b
  simp only [DarkPort.term, DarkPort.normSq_amp_e]
  have hne : ¬ (l + d = DarkPort.level a + DarkPort.level b) := by omega
  simp [hne]

theorem DarkPort.prob_zero_of_ge (d : ℕ) (hd : 5 ≤ d) : DarkPort.prob d = 0 := by
  rw [DarkPort.prob_eq]
  refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun a _ =>
    Finset.sum_eq_zero fun b _ => ?_
  have ha := DarkPort.level_le a
  have hb := DarkPort.level_le b
  simp only [DarkPort.term, DarkPort.normSq_amp_e]
  have hne : ¬ (l + d = DarkPort.level a + DarkPort.level b) := by omega
  simp [hne]

theorem DarkPort.choose_four_two : Nat.choose 4 2 = 6 := rfl

theorem DarkPort.prob_zero : DarkPort.prob 0 = 57 / 128 := by
  rw [DarkPort.prob_eq]
  simp [Finset.sum_range_succ, DarkPort.term, DarkPort.normSq_amp_e, DarkPort.level,
    DarkPort.weights, DarkPort.K, Nat.factorial, DarkPort.choose_four_two]
  norm_num

theorem DarkPort.prob_one : DarkPort.prob 1 = 6 / 128 := by
  rw [DarkPort.prob_eq]
  simp [Finset.sum_range_succ, DarkPort.term, DarkPort.normSq_amp_e, DarkPort.level,
    DarkPort.weights, DarkPort.K, Nat.factorial]
  norm_num

theorem DarkPort.prob_two : DarkPort.prob 2 = 44 / 128 := by
  rw [DarkPort.prob_eq]
  simp [Finset.sum_range_succ, DarkPort.term, DarkPort.normSq_amp_e, DarkPort.level,
    DarkPort.weights, DarkPort.K, Nat.factorial]
  norm_num

theorem DarkPort.prob_three : DarkPort.prob 3 = 18 / 128 := by
  rw [DarkPort.prob_eq]
  simp [Finset.sum_range_succ, DarkPort.term, DarkPort.normSq_amp_e, DarkPort.level,
    DarkPort.weights, DarkPort.K, Nat.factorial]
  norm_num

theorem DarkPort.prob_four : DarkPort.prob 4 = 3 / 128 := by
  rw [DarkPort.prob_eq]
  simp [Finset.sum_range_succ, DarkPort.term, DarkPort.normSq_amp_e, DarkPort.level,
    DarkPort.weights, DarkPort.K, Nat.factorial, DarkPort.choose_four_two]
  norm_num

theorem DarkPort.series_zero :
    HasSum (fun n : ℕ => DarkPort.prob n * (-1 : ℝ) ^ n) (80 / 128) := by
  have hs := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) (s := Finset.range 5)
    (f := fun n : ℕ => DarkPort.prob n * (-1 : ℝ) ^ n) (fun n hn => by
      simp only [Finset.mem_range, not_lt] at hn
      rw [DarkPort.prob_zero_of_ge n hn, zero_mul])
  convert hs using 1
  norm_num [Finset.sum_range_succ, DarkPort.prob_zero, DarkPort.prob_one, DarkPort.prob_two,
    DarkPort.prob_three, DarkPort.prob_four]

theorem DarkPort.series_one :
    HasSum (fun n : ℕ => DarkPort.prob (n + 1) * ((n : ℝ) + 1) * (-1 : ℝ) ^ n) (-40 / 128) := by
  have hs := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) (s := Finset.range 4)
    (f := fun n : ℕ => DarkPort.prob (n + 1) * ((n : ℝ) + 1) * (-1 : ℝ) ^ n) (fun n hn => by
      simp only [Finset.mem_range, not_lt] at hn
      rw [DarkPort.prob_zero_of_ge (n + 1) (by omega), zero_mul, zero_mul])
  convert hs using 1
  norm_num [Finset.sum_range_succ, DarkPort.prob_zero, DarkPort.prob_one, DarkPort.prob_two,
    DarkPort.prob_three, DarkPort.prob_four]

theorem DarkPort.series_two :
    HasSum (fun n : ℕ => DarkPort.prob (n + 2) * ((n : ℝ) + 2) * ((n : ℝ) + 1) * (-1 : ℝ) ^ n)
      (16 / 128) := by
  have hs := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) (s := Finset.range 3)
    (f := fun n : ℕ => DarkPort.prob (n + 2) * ((n : ℝ) + 2) * ((n : ℝ) + 1) * (-1 : ℝ) ^ n)
    (fun n hn => by
      simp only [Finset.mem_range, not_lt] at hn
      rw [DarkPort.prob_zero_of_ge (n + 2) (by omega), zero_mul, zero_mul, zero_mul])
  convert hs using 1
  norm_num [Finset.sum_range_succ, DarkPort.prob_zero, DarkPort.prob_one, DarkPort.prob_two,
    DarkPort.prob_three, DarkPort.prob_four]

theorem DarkPort.mixture_nonneg (i : ℕ) : 0 ≤ DarkPort.mixture i := by
  unfold DarkPort.mixture; split_ifs <;> norm_num

theorem DarkPort.mixture_hasSum : HasSum DarkPort.mixture 1 := by
  show HasSum (fun i : ℕ => if i = 0 then (1 : ℝ) else 0) 1
  exact hasSum_ite_eq 0 1

theorem DarkPort.weights_nonneg (i a : ℕ) : 0 ≤ DarkPort.weights i a := by
  unfold DarkPort.weights; split_ifs <;> norm_num

theorem DarkPort.weights_hasSum (i : ℕ) : HasSum (DarkPort.weights i) 1 := by
  have hs := hasSum_sum_of_ne_finset_zero (L := SummationFilter.unconditional ℕ) (s := Finset.range 2) (f := DarkPort.weights i)
    (fun b hb => by
      simp only [Finset.mem_range, not_lt] at hb
      simp [DarkPort.weights, show b ≠ 0 by omega, show b ≠ 1 by omega])
  convert hs using 1
  simp [Finset.sum_range_succ, DarkPort.weights]
  norm_num

theorem DarkPort.vectors_hasSum (i a : ℕ) :
    HasSum (fun k : ℕ => ‖DarkPort.vectors i a k‖ ^ 2) 1 := by
  convert hasSum_ite_eq (DarkPort.level a) (1 : ℝ) using 1
  funext k
  by_cases hk : k = DarkPort.level a <;> simp [DarkPort.vectors, DarkPort.e, hk]

/-- The dark-port probabilities of two copies of `(3/4)|1⟩⟨1| + (1/4)|2⟩⟨2|` violate the
log-convexity inequality at `parameter = -1`. -/
theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have key := h DarkPort.mixture DarkPort.weights DarkPort.vectors DarkPort.mixture_nonneg
    DarkPort.mixture_hasSum DarkPort.weights_nonneg DarkPort.weights_hasSum
    DarkPort.vectors_hasSum (-1) ⟨le_refl _, by norm_num⟩ (80 / 128) (-40 / 128) (16 / 128)
    DarkPort.series_zero DarkPort.series_one DarkPort.series_two
  norm_num at key
