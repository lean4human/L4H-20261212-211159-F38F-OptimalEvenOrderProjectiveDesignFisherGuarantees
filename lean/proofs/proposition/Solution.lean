import Target

private abbrev DesignSpace (d t : ℕ) :=
  (s : Fin t) → (Fin (s.val + 1) → Fin d) → (Fin (s.val + 1) → Fin d) → ℂ

private lemma continuous_finCons {n : ℕ} :
    Continuous (fun p : ℝ × (Fin n → ℝ) => Fin.cons (α := fun _ => ℝ) p.1 p.2) := by
  rw [continuous_pi_iff]
  intro j
  refine Fin.cases ?_ (fun i => ?_) j
  · exact continuous_fst
  · exact (continuous_apply i).comp continuous_snd

private lemma continuous_simplexStep {n : ℕ} :
    Continuous (fun p : ℝ × (Fin (n + 1) → ℝ) =>
      Fin.cons (α := fun _ => ℝ) p.1 (fun i : Fin (n + 1) => (1 - p.1) * p.2 i)) := by
  have h : Continuous (fun p : ℝ × (Fin (n + 1) → ℝ) =>
      (p.1, fun i : Fin (n + 1) => (1 - p.1) * p.2 i)) :=
    Continuous.prodMk continuous_fst
      (continuous_pi fun i => (continuous_const.sub continuous_fst).mul
        ((continuous_apply i).comp continuous_snd))
  exact (continuous_finCons (n := n + 1)).comp h

private lemma hasDerivAt_neg_one_sub_pow_div (q : ℕ) (x : ℝ) :
    HasDerivAt (fun u : ℝ => -((1 - u) ^ (q + 1)) / ((q + 1 : ℕ) : ℝ))
      ((1 - x) ^ q) x := by
  have h1 : HasDerivAt (fun u : ℝ => 1 - u) (-1) x := by
    have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    change HasDerivAt (fun u : ℝ => 1 - u) (0 - 1) x at h
    simpa using h
  have h2 : HasDerivAt (fun u : ℝ => (1 - u) ^ (q + 1))
      (((q + 1 : ℕ) : ℝ) * (1 - x) ^ q * (-1)) x := by
    convert h1.pow (q + 1) using 1
    simp
  have h3 : HasDerivAt (fun u : ℝ => -((1 - u) ^ (q + 1)) / ((q + 1 : ℕ) : ℝ))
      (-(((q + 1 : ℕ) : ℝ) * (1 - x) ^ q * (-1)) / ((q + 1 : ℕ) : ℝ)) x :=
    (h2.neg).div_const ((q + 1 : ℕ) : ℝ)
  have hq : ((q + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hval : -(((q + 1 : ℕ) : ℝ) * (1 - x) ^ q * (-1)) / ((q + 1 : ℕ) : ℝ) = (1 - x) ^ q := by
    field_simp [hq]
  rwa [hval] at h3

private lemma beta_integral (p q : ℕ) :
    ∫ u in (0 : ℝ)..1, u ^ p * (1 - u) ^ q =
      ((p.factorial : ℝ) * (q.factorial : ℝ)) / ((p + q + 1).factorial : ℝ) := by
  induction p generalizing q with
  | zero =>
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ => -((1 - u) ^ (q + 1)) / ((q + 1 : ℕ) : ℝ))
          ((1 - x) ^ q) x := fun x _ => hasDerivAt_neg_one_sub_pow_div q x
    have hint : IntervalIntegrable (fun u : ℝ => (1 - u) ^ q) MeasureTheory.volume 0 1 :=
      Continuous.intervalIntegrable (by fun_prop) 0 1
    have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    simp only [pow_zero, one_mul]
    rw [hval]
    simp only [sub_self, zero_pow (Nat.succ_ne_zero q), neg_zero, zero_div, sub_zero, one_pow,
      zero_sub]
    simp only [Nat.factorial_zero, Nat.cast_one, one_mul, zero_add, Nat.factorial_succ,
      Nat.cast_mul]
    have hq : (q.factorial : ℝ) ≠ 0 := by positivity
    have hq1 : ((q + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp [hq, hq1]
  | succ p ih =>
    have hu : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ => u ^ (p + 1)) (((p + 1 : ℕ) : ℝ) * x ^ p) x := by
      intro x _
      simpa using (hasDerivAt_pow (p + 1) x)
    have hv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun u : ℝ => -((1 - u) ^ (q + 1)) / ((q + 1 : ℕ) : ℝ))
          ((1 - x) ^ q) x := fun x _ => hasDerivAt_neg_one_sub_pow_div q x
    have hiu : IntervalIntegrable (fun x : ℝ => ((p + 1 : ℕ) : ℝ) * x ^ p)
        MeasureTheory.volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
    have hiv : IntervalIntegrable (fun x : ℝ => (1 - x) ^ q)
        MeasureTheory.volume 0 1 := Continuous.intervalIntegrable (by fun_prop) 0 1
    have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hiu hiv
    rw [hparts]
    simp only [sub_self, zero_pow (Nat.succ_ne_zero q), neg_zero, zero_div, mul_zero,
      zero_pow (Nat.succ_ne_zero p), zero_mul, sub_zero, zero_sub]
    have hrew : (fun x : ℝ => ((p + 1 : ℕ) : ℝ) * x ^ p *
        (-((1 - x) ^ (q + 1)) / ((q + 1 : ℕ) : ℝ))) =
        (fun x : ℝ => (-(((p + 1 : ℕ) : ℝ) / ((q + 1 : ℕ) : ℝ))) *
          (x ^ p * (1 - x) ^ (q + 1))) := by
      funext x
      ring
    rw [hrew, intervalIntegral.integral_const_mul, ih (q + 1)]
    have h1 : p + (q + 1) + 1 = p + 1 + q + 1 := by omega
    rw [h1]
    have hq1 : ((q + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfac : ((p + 1 + q + 1).factorial : ℝ) ≠ 0 := by positivity
    simp only [Nat.factorial_succ, Nat.cast_mul]
    field_simp [hq1, hfac]

private noncomputable def simplexExpect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ n : ℕ, ((Fin (n + 1) → ℝ) → E) → E
  | 0, f => f (fun _ => 1)
  | n + 1, f =>
      ((n + 1 : ℕ) : ℝ) • ∫ u in (0 : ℝ)..1,
        ((1 - u) ^ n) • simplexExpect n
          (fun t => f (Fin.cons (α := fun _ => ℝ) u (fun i => (1 - u) * t i)))

private lemma continuous_simplexExpect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {X : Type*} [TopologicalSpace X] :
    ∀ (n : ℕ) {f : X → (Fin (n + 1) → ℝ) → E},
      Continuous (fun p : X × (Fin (n + 1) → ℝ) => f p.1 p.2) →
      Continuous (fun x : X => simplexExpect n (f x))
  | 0, f, hf => by
    change Continuous (fun x : X => f x (fun _ => 1))
    exact hf.comp (continuous_id.prodMk continuous_const)
  | n + 1, f, hf => by
    change Continuous (fun x : X => ((n + 1 : ℕ) : ℝ) • ∫ u in (0 : ℝ)..1,
      ((1 - u) ^ n) • simplexExpect n
        (fun t => f x (Fin.cons (α := fun _ => ℝ) u (fun i => (1 - u) * t i))))
    have hinner : Continuous (fun p : (X × ℝ) × (Fin (n + 1) → ℝ) =>
        f p.1.1 (Fin.cons (α := fun _ => ℝ) p.1.2 (fun i => (1 - p.1.2) * p.2 i))) :=
      hf.comp (Continuous.prodMk (continuous_fst.comp continuous_fst)
        (continuous_simplexStep.comp (Continuous.prodMk (continuous_snd.comp continuous_fst)
          continuous_snd)))
    have hrec : Continuous (fun p : X × ℝ =>
        simplexExpect n (fun t => f p.1 (Fin.cons (α := fun _ => ℝ) p.2 (fun i => (1 - p.2) * t i)))) :=
      continuous_simplexExpect n hinner
    have hprod : Continuous (fun p : X × ℝ =>
        ((1 - p.2) ^ n) •
          simplexExpect n (fun t => f p.1 (Fin.cons (α := fun _ => ℝ) p.2 (fun i => (1 - p.2) * t i)))) :=
      ((continuous_const.sub continuous_snd).pow n).smul hrec
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hprod 0 1).const_smul _

private lemma simplexExpect_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] :
    ∀ (n : ℕ) (c : E), simplexExpect n (fun _ => c) = c
  | 0, _ => rfl
  | n + 1, c => by
    simp only [simplexExpect, simplexExpect_const n c]
    rw [intervalIntegral.integral_smul_const]
    have hbeta := beta_integral 0 n
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add] at hbeta
    rw [hbeta, smul_smul]
    have hne : ((n + 1).factorial : ℝ) ≠ 0 := by positivity
    have h1 : ((n + 1 : ℕ) : ℝ) * ((n.factorial : ℝ) / ((n + 1).factorial : ℝ)) = 1 := by
      simp only [Nat.factorial_succ, Nat.cast_mul]
      field_simp [hne]
    rw [h1, one_smul]

private lemma simplexExpect_sub_const (c : ℝ) :
    ∀ (m : ℕ) (f : (Fin (m + 1) → ℝ) → ℝ), Continuous f →
      simplexExpect m (fun p => f p - c) = simplexExpect m f - c
  | 0, _, _ => rfl
  | m + 1, f, hf => by
    simp only [simplexExpect, smul_eq_mul]
    have hinner : Continuous (fun q : ℝ × (Fin (m + 1) → ℝ) =>
        f (Fin.cons (α := fun _ => ℝ) q.1 (fun i => (1 - q.1) * q.2 i))) :=
      hf.comp continuous_simplexStep
    have hstep : ∀ u : ℝ,
        simplexExpect m (fun t => f (Fin.cons (α := fun _ => ℝ) u (fun i => (1 - u) * t i)) - c) =
        simplexExpect m (fun t => f (Fin.cons (α := fun _ => ℝ) u (fun i => (1 - u) * t i))) - c :=
      fun u => simplexExpect_sub_const c m _ (hinner.comp (continuous_const.prodMk continuous_id))
    simp_rw [hstep, mul_sub]
    have hcont1 : Continuous (fun u : ℝ =>
        (1 - u) ^ m * simplexExpect m
          (fun t => f (Fin.cons (α := fun _ => ℝ) u (fun i => (1 - u) * t i)))) :=
      ((continuous_const.sub continuous_id).pow m).mul (continuous_simplexExpect m hinner)
    have hcont2 : Continuous (fun u : ℝ => (1 - u) ^ m * c) := by fun_prop
    rw [intervalIntegral.integral_sub (hcont1.intervalIntegrable 0 1)
      (hcont2.intervalIntegrable 0 1), mul_sub]
    congr 1
    rw [intervalIntegral.integral_mul_const]
    have hbeta := beta_integral 0 m
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add] at hbeta
    rw [hbeta]
    have hne : ((m + 1).factorial : ℝ) ≠ 0 := by positivity
    simp only [Nat.factorial_succ, Nat.cast_mul]
    field_simp [hne]

private lemma simplexExpect_map {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) :
    ∀ (n : ℕ) {f : (Fin (n + 1) → ℝ) → E}, Continuous f →
      L (simplexExpect n f) = simplexExpect n (fun t => L (f t))
  | 0, _, _ => rfl
  | n + 1, f, hf => by
    simp only [simplexExpect, map_smul]
    congr 1
    have hinner : Continuous (fun p : ℝ × (Fin (n + 1) → ℝ) =>
        f (Fin.cons (α := fun _ => ℝ) p.1 (fun i => (1 - p.1) * p.2 i))) :=
      hf.comp continuous_simplexStep
    have hcont : Continuous (fun u : ℝ =>
        ((1 - u) ^ n) • simplexExpect n
          (fun t => f (Fin.cons (α := fun _ => ℝ) u (fun i => (1 - u) * t i)))) :=
      ((continuous_const.sub continuous_id).pow n).smul (continuous_simplexExpect n hinner)
    rw [← L.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 1)]
    congr 1
    funext u
    rw [map_smul]
    congr 1
    have hfu : Continuous (fun t : Fin (n + 1) → ℝ =>
        f (Fin.cons (α := fun _ => ℝ) u (fun i => (1 - u) * t i))) :=
      hinner.comp (continuous_const.prodMk continuous_id)
    exact simplexExpect_map L n hfu

private lemma simplexExpect_pos :
    ∀ (n : ℕ) {f : (Fin (n + 1) → ℝ) → ℝ}, Continuous f →
      (∀ t : Fin (n + 1) → ℝ, (∀ i, 0 ≤ t i) → (∑ i, t i) = 1 → 0 < f t) →
      0 < simplexExpect n f
  | 0, f, _, hpos => by
    refine hpos (fun _ => 1) (fun _ => zero_le_one) ?_
    simp
  | n + 1, f, hf, hpos => by
    simp only [simplexExpect, smul_eq_mul]
    have hinner : Continuous (fun p : ℝ × (Fin (n + 1) → ℝ) =>
        f (Fin.cons (α := fun _ => ℝ) p.1 (fun i => (1 - p.1) * p.2 i))) :=
      hf.comp continuous_simplexStep
    have hrec_cont : Continuous (fun u : ℝ =>
        simplexExpect n (fun t => f (Fin.cons (α := fun _ => ℝ) u (fun i => (1 - u) * t i)))) :=
      continuous_simplexExpect n hinner
    have hg_cont : Continuous (fun u : ℝ =>
        (1 - u) ^ n * simplexExpect n
          (fun t => f (Fin.cons (α := fun _ => ℝ) u (fun i => (1 - u) * t i)))) :=
      ((continuous_const.sub continuous_id).pow n).mul hrec_cont
    have hrec_pos : ∀ u ∈ Set.Icc (0 : ℝ) 1,
        0 < simplexExpect n (fun t => f (Fin.cons (α := fun _ => ℝ) u (fun i => (1 - u) * t i))) := by
      intro u hu
      refine simplexExpect_pos n (hinner.comp (continuous_const.prodMk continuous_id)) ?_
      intro t ht hsum
      refine hpos _ ?_ ?_
      · intro j
        refine Fin.cases ?_ ?_ j
        · simpa using hu.1
        · intro i
          exact mul_nonneg (sub_nonneg.mpr hu.2) (ht i)
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum, hsum, mul_one]
        ring
    refine mul_pos (by positivity) ?_
    refine intervalIntegral.integral_pos zero_lt_one hg_cont.continuousOn ?_ ?_
    · intro u hu
      exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hu.2) n)
        (le_of_lt (hrec_pos u ⟨le_of_lt hu.1, hu.2⟩))
    · refine ⟨(1 / 2 : ℝ), ⟨by norm_num, by norm_num⟩, ?_⟩
      exact mul_pos (by positivity) (hrec_pos (1 / 2) ⟨by norm_num, by norm_num⟩)

private lemma simplexExpect_smul_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (c : ℝ) :
    ∀ (n : ℕ) (f : (Fin (n + 1) → ℝ) → E),
      simplexExpect n (fun t => c • f t) = c • simplexExpect n f
  | 0, _ => rfl
  | n + 1, f => by
    simp only [simplexExpect, simplexExpect_smul_real c n]
    have hrew : (fun u : ℝ => ((1 - u) ^ n) •
        (c • simplexExpect n (fun t => f (Fin.cons (α := fun _ => ℝ) u (fun i => (1 - u) * t i))))) =
        (fun u : ℝ => c • (((1 - u) ^ n) •
          simplexExpect n (fun t => f (Fin.cons (α := fun _ => ℝ) u (fun i => (1 - u) * t i))))) := by
      funext u
      rw [smul_comm]
    rw [hrew, intervalIntegral.integral_smul, smul_comm]

private lemma simplexExpect_prod_pow :
    ∀ (n : ℕ) (α : Fin (n + 1) → ℕ),
      simplexExpect n (fun t => ∏ i : Fin (n + 1), t i ^ α i) =
        ((n.factorial : ℝ) * (∏ i : Fin (n + 1), ((α i).factorial : ℝ))) /
          ((n + ∑ i : Fin (n + 1), α i).factorial : ℝ)
  | 0, α => by
    simp only [simplexExpect, Nat.factorial_zero, Nat.cast_one, one_mul, zero_add]
    rw [Fin.prod_univ_one, Fin.prod_univ_one, Fin.sum_univ_one, one_pow]
    have hne : ((α 0).factorial : ℝ) ≠ 0 := by positivity
    exact (div_self hne).symm
  | n + 1, α => by
    simp only [simplexExpect, smul_eq_mul]
    have hsplit : ∀ u : ℝ,
        simplexExpect n (fun t => ∏ i : Fin (n + 2),
          (Fin.cons (α := fun _ => ℝ) u (fun j => (1 - u) * t j) i) ^ α i) =
        (u ^ α 0 * (1 - u) ^ (∑ j : Fin (n + 1), α j.succ)) *
          simplexExpect n (fun t => ∏ j : Fin (n + 1), t j ^ α j.succ) := by
      intro u
      have hfun : (fun t : Fin (n + 1) → ℝ => ∏ i : Fin (n + 2),
            (Fin.cons (α := fun _ => ℝ) u (fun j => (1 - u) * t j) i) ^ α i) =
          (fun t : Fin (n + 1) → ℝ =>
            (u ^ α 0 * (1 - u) ^ (∑ j : Fin (n + 1), α j.succ)) •
              (∏ j : Fin (n + 1), t j ^ α j.succ)) := by
        funext t
        rw [Fin.prod_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, mul_pow, Finset.prod_mul_distrib,
          Finset.prod_pow_eq_pow_sum, smul_eq_mul, mul_assoc]
      rw [hfun, simplexExpect_smul_real]
      rfl
    simp_rw [hsplit]
    rw [simplexExpect_prod_pow n (fun j => α j.succ)]
    set S := ∑ j : Fin (n + 1), α j.succ
    set P := ∏ j : Fin (n + 1), ((α j.succ).factorial : ℝ)
    have hrew : (fun u : ℝ => (1 - u) ^ n * (u ^ α 0 * (1 - u) ^ S *
        ((n.factorial : ℝ) * P / ((n + S).factorial : ℝ)))) =
        (fun u : ℝ => ((n.factorial : ℝ) * P / ((n + S).factorial : ℝ)) *
          (u ^ α 0 * (1 - u) ^ (n + S))) := by
      funext u
      rw [pow_add]
      ring
    rw [hrew, intervalIntegral.integral_const_mul, beta_integral (α 0) (n + S)]
    rw [Fin.prod_univ_succ, Fin.sum_univ_succ]
    have hsum : α 0 + (n + S) + 1 = n + 1 + (α 0 + S) := by omega
    rw [hsum]
    have h1 : ((n + S).factorial : ℝ) ≠ 0 := by positivity
    have h2 : ((n + 1 + (α 0 + S)).factorial : ℝ) ≠ 0 := by positivity
    simp only [Nat.factorial_succ, Nat.cast_mul]
    field_simp [h1, h2]
    dsimp only [S, P]
    ring

private noncomputable def torusExpect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∀ d : ℕ, ((Fin d → ℝ) → E) → E
  | 0, g => g Fin.elim0
  | d + 1, g =>
      (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi),
        torusExpect d (fun rest => g (Fin.cons (α := fun _ => ℝ) θ rest))

private lemma continuous_torusExpect {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {X : Type*} [TopologicalSpace X] :
    ∀ (d : ℕ) {g : X → (Fin d → ℝ) → E},
      Continuous (fun p : X × (Fin d → ℝ) => g p.1 p.2) →
      Continuous (fun x : X => torusExpect d (g x))
  | 0, _, hg => hg.comp (continuous_id.prodMk continuous_const)
  | d + 1, g, hg => by
    change Continuous (fun x : X => (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..(2 * Real.pi),
      torusExpect d (fun rest => g x (Fin.cons (α := fun _ => ℝ) θ rest)))
    have hinner : Continuous (fun p : (X × ℝ) × (Fin d → ℝ) =>
        g p.1.1 (Fin.cons (α := fun _ => ℝ) p.1.2 p.2)) :=
      hg.comp (Continuous.prodMk (continuous_fst.comp continuous_fst)
        (continuous_finCons.comp (Continuous.prodMk (continuous_snd.comp continuous_fst)
          continuous_snd)))
    have hrec : Continuous (fun p : X × ℝ =>
        torusExpect d (fun rest => g p.1 (Fin.cons (α := fun _ => ℝ) p.2 rest))) :=
      continuous_torusExpect d hinner
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      hrec 0 (2 * Real.pi)).const_smul _

private lemma torusExpect_sub_const (c : ℝ) :
    ∀ (k : ℕ) (g : (Fin k → ℝ) → ℝ), Continuous g →
      torusExpect k (fun θ => g θ - c) = torusExpect k g - c
  | 0, _, _ => rfl
  | k + 1, g, hg => by
    simp only [torusExpect, smul_eq_mul]
    have hinner : Continuous (fun q : ℝ × (Fin k → ℝ) =>
        g (Fin.cons (α := fun _ => ℝ) q.1 q.2)) :=
      hg.comp continuous_finCons
    have hstep : ∀ θ : ℝ,
        torusExpect k (fun rest => g (Fin.cons (α := fun _ => ℝ) θ rest) - c) =
        torusExpect k (fun rest => g (Fin.cons (α := fun _ => ℝ) θ rest)) - c :=
      fun θ => torusExpect_sub_const c k _ (hinner.comp (continuous_const.prodMk continuous_id))
    simp_rw [hstep]
    have hcont1 : Continuous (fun θ : ℝ =>
        torusExpect k (fun rest => g (Fin.cons (α := fun _ => ℝ) θ rest))) :=
      continuous_torusExpect k hinner
    rw [intervalIntegral.integral_sub (hcont1.intervalIntegrable 0 (2 * Real.pi))
      (continuous_const.intervalIntegrable 0 (2 * Real.pi)), mul_sub]
    congr 1
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    field_simp [hpi]

private lemma torusExpect_map {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) :
    ∀ (d : ℕ) {g : (Fin d → ℝ) → E}, Continuous g →
      L (torusExpect d g) = torusExpect d (fun θ => L (g θ))
  | 0, _, _ => rfl
  | d + 1, g, hg => by
    simp only [torusExpect, map_smul]
    congr 1
    have hinner : Continuous (fun p : ℝ × (Fin d → ℝ) =>
        g (Fin.cons (α := fun _ => ℝ) p.1 p.2)) :=
      hg.comp continuous_finCons
    have hcont : Continuous (fun θ : ℝ =>
        torusExpect d (fun rest => g (Fin.cons (α := fun _ => ℝ) θ rest))) :=
      continuous_torusExpect d hinner
    rw [← L.intervalIntegral_comp_comm (hcont.intervalIntegrable 0 (2 * Real.pi))]
    congr 1
    funext θ
    exact torusExpect_map L d (hinner.comp (continuous_const.prodMk continuous_id))

private lemma torusExpect_pos :
    ∀ (d : ℕ) {g : (Fin d → ℝ) → ℝ}, Continuous g →
      (∀ θ : Fin d → ℝ, 0 < g θ) → 0 < torusExpect d g
  | 0, _, _, hpos => hpos Fin.elim0
  | d + 1, g, hg, hpos => by
    simp only [torusExpect, smul_eq_mul]
    have hinner : Continuous (fun p : ℝ × (Fin d → ℝ) =>
        g (Fin.cons (α := fun _ => ℝ) p.1 p.2)) :=
      hg.comp continuous_finCons
    have hcont : Continuous (fun θ : ℝ =>
        torusExpect d (fun rest => g (Fin.cons (α := fun _ => ℝ) θ rest))) :=
      continuous_torusExpect d hinner
    have hrec_pos : ∀ θ : ℝ, 0 < torusExpect d
        (fun rest => g (Fin.cons (α := fun _ => ℝ) θ rest)) := fun θ =>
      torusExpect_pos d (hinner.comp (continuous_const.prodMk continuous_id))
        (fun rest => hpos (Fin.cons (α := fun _ => ℝ) θ rest))
    refine mul_pos (by positivity) ?_
    refine intervalIntegral.integral_pos (by positivity) hcont.continuousOn
      (fun θ _ => le_of_lt (hrec_pos θ))
      ⟨0, ⟨le_rfl, by positivity⟩, hrec_pos 0⟩

private lemma integral_exp_int_mul (k : ℤ) :
    ((2 * Real.pi)⁻¹ : ℝ) •
      ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ))) =
      if k = 0 then (1 : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, zero_mul, mul_zero, Complex.exp_zero, ite_true,
      intervalIntegral.integral_const, sub_zero, smul_smul]
    have hpi : (2 * Real.pi) ≠ 0 := by positivity
    rw [inv_mul_cancel₀ hpi, one_smul]
  · simp only [hk, ite_false]
    have hkc : (Complex.I * (k : ℂ)) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun θ : ℝ =>
          Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ))) / (Complex.I * (k : ℂ)))
          (Complex.exp (Complex.I * ((k : ℂ) * (x : ℂ)))) x := by
      intro x _
      have h1 : HasDerivAt (fun θ : ℝ => (θ : ℂ)) (1 : ℂ) x := Complex.ofRealCLM.hasDerivAt
      have h2 : HasDerivAt (fun θ : ℝ => (Complex.I * (k : ℂ)) * (θ : ℂ))
          (Complex.I * (k : ℂ)) x := by
        simpa using h1.const_mul (Complex.I * (k : ℂ))
      have h3 : HasDerivAt (fun θ : ℝ => Complex.exp ((Complex.I * (k : ℂ)) * (θ : ℂ)))
          (Complex.exp ((Complex.I * (k : ℂ)) * (x : ℂ)) * (Complex.I * (k : ℂ))) x :=
        h2.cexp
      have h4 := h3.div_const (Complex.I * (k : ℂ))
      convert h4 using 1
      · funext θ
        rw [mul_assoc]
      · rw [mul_assoc, mul_div_cancel_right₀ _ hkc]
    have hint : IntervalIntegrable
        (fun θ : ℝ => Complex.exp (Complex.I * ((k : ℂ) * (θ : ℂ))))
        MeasureTheory.volume 0 (2 * Real.pi) :=
      Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hexp : Complex.exp (Complex.I * ((k : ℂ) * ((2 * Real.pi : ℝ) : ℂ))) = 1 := by
      have hrew : Complex.I * ((k : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) =
          (k : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        ring
      rw [hrew, Complex.exp_int_mul_two_pi_mul_I]
    rw [hexp]
    simp

private lemma torusExpect_mul_const (c : ℂ) :
    ∀ (d : ℕ) (g : (Fin d → ℝ) → ℂ),
      torusExpect d (fun θ => c * g θ) = c * torusExpect d g
  | 0, _ => rfl
  | d + 1, g => by
    simp only [torusExpect, torusExpect_mul_const c d]
    rw [intervalIntegral.integral_const_mul, Complex.real_smul, Complex.real_smul]
    ring

private lemma torusExpect_prod_exp :
    ∀ (d : ℕ) (k : Fin d → ℤ),
      torusExpect d (fun θ => ∏ i : Fin d, Complex.exp (Complex.I * ((k i : ℂ) * (θ i : ℂ)))) =
        if ∀ i : Fin d, k i = 0 then (1 : ℂ) else 0
  | 0, _ => by
    simp [torusExpect]
  | d + 1, k => by
    simp only [torusExpect]
    have hsplit : ∀ θ : ℝ,
        torusExpect d (fun rest => ∏ i : Fin (d + 1),
          Complex.exp (Complex.I * ((k i : ℂ) * ((Fin.cons (α := fun _ => ℝ) θ rest i : ℝ) : ℂ)))) =
        Complex.exp (Complex.I * ((k 0 : ℂ) * (θ : ℂ))) *
          torusExpect d (fun rest => ∏ j : Fin d,
            Complex.exp (Complex.I * ((k j.succ : ℂ) * (rest j : ℂ)))) := by
      intro θ
      have hfun : (fun rest : Fin d → ℝ => ∏ i : Fin (d + 1),
            Complex.exp (Complex.I * ((k i : ℂ) * ((Fin.cons (α := fun _ => ℝ) θ rest i : ℝ) : ℂ)))) =
          (fun rest : Fin d → ℝ =>
            Complex.exp (Complex.I * ((k 0 : ℂ) * (θ : ℂ))) *
              ∏ j : Fin d, Complex.exp (Complex.I * ((k j.succ : ℂ) * (rest j : ℂ)))) := by
        funext rest
        rw [Fin.prod_univ_succ]
        simp
      rw [hfun, torusExpect_mul_const]
    simp_rw [hsplit]
    rw [torusExpect_prod_exp d (fun j => k j.succ), intervalIntegral.integral_mul_const]
    have hsmul : ((2 * Real.pi)⁻¹ : ℝ) •
        ((∫ θ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (Complex.I * ((k 0 : ℂ) * (θ : ℂ)))) *
          (if ∀ j : Fin d, k j.succ = 0 then (1 : ℂ) else 0)) =
        (((2 * Real.pi)⁻¹ : ℝ) •
          ∫ θ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (Complex.I * ((k 0 : ℂ) * (θ : ℂ)))) *
          (if ∀ j : Fin d, k j.succ = 0 then (1 : ℂ) else 0) := by
      rw [Complex.real_smul, Complex.real_smul, mul_assoc]
    rw [hsmul, integral_exp_int_mul (k 0)]
    by_cases h0 : k 0 = 0
    · by_cases hrest : ∀ j : Fin d, k j.succ = 0
      · have hall : ∀ i : Fin (d + 1), k i = 0 := Fin.forall_fin_succ.mpr ⟨h0, hrest⟩
        simp [h0, hrest, hall]
      · have hnot : ¬ ∀ i : Fin (d + 1), k i = 0 := fun h => hrest (fun j => h j.succ)
        simp [h0, hrest, hnot]
    · have hnot : ¬ ∀ i : Fin (d + 1), k i = 0 := fun h => h0 (h 0)
      simp [h0, hnot]

private lemma isCompact_convexHull_of_isCompact {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {s : Set E}
    (hs : IsCompact s) (hne : s.Nonempty) : IsCompact (convexHull ℝ s) := by
  classical
  let N := Module.finrank ℝ E + 1
  let Δ : Set (Fin N → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ (∑ i, w i) = 1}
  have hΔ_compact : IsCompact Δ := by
    have hsub : Δ ⊆ Set.pi Set.univ (fun _ : Fin N => Set.Icc (0 : ℝ) 1) := by
      intro w hw i _
      refine ⟨hw.1 i, ?_⟩
      calc w i ≤ ∑ j : Fin N, w j :=
            Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)
        _ = 1 := hw.2
    have hclosed : IsClosed Δ := by
      have h1 : IsClosed {w : Fin N → ℝ | ∀ i : Fin N, 0 ≤ w i} := by
        have heq : {w : Fin N → ℝ | ∀ i : Fin N, 0 ≤ w i} =
            ⋂ i : Fin N, {w : Fin N → ℝ | (0 : ℝ) ≤ w i} := by
          ext w; simp
        rw [heq]
        exact isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)
      have h2 : IsClosed {w : Fin N → ℝ | (∑ i : Fin N, w i) = 1} :=
        isClosed_eq (continuous_finsetSum Finset.univ fun i _ => continuous_apply i) continuous_const
      exact h1.inter h2
    exact (isCompact_univ_pi fun _ => isCompact_Icc).of_isClosed_subset hclosed hsub
  let K : Set ((Fin N → ℝ) × (Fin N → E)) := Δ ×ˢ Set.pi Set.univ (fun _ => s)
  have hK_compact : IsCompact K := hΔ_compact.prod (isCompact_univ_pi fun _ => hs)
  let comb : (Fin N → ℝ) × (Fin N → E) → E := fun p => ∑ i : Fin N, p.1 i • p.2 i
  have hcomb_cont : Continuous comb :=
    continuous_finsetSum Finset.univ fun i _ =>
      ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)
  have heq : convexHull ℝ s = comb '' K := by
    apply Set.Subset.antisymm
    · intro x hx
      rw [convexHull_eq_union] at hx
      rcases Set.mem_iUnion.mp hx with ⟨t, ht⟩
      rcases Set.mem_iUnion.mp ht with ⟨hts, hrest⟩
      rcases Set.mem_iUnion.mp hrest with ⟨hind, hxt⟩
      have hcard : t.card ≤ N := by
        have h1 : t.card ≤ Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : t → E))) + 1 := by
          simpa [Fintype.card_coe] using hind.card_le_finrank_succ
        have h2 : Module.finrank ℝ (vectorSpan ℝ (Set.range ((↑) : t → E))) ≤ Module.finrank ℝ E :=
          Submodule.finrank_le _
        omega
      rw [mem_convexHull_iff_exists_fintype] at hxt
      rcases hxt with ⟨ι, hι, w, z, hw0, hw1, hzt, hsum⟩
      let e : t ≃ Fin t.card := (Fintype.equivFin t).trans (finCongr (Fintype.card_coe t))
      rcases hne with ⟨x0, hx0⟩
      let w' : Fin N → ℝ := fun k =>
        if hk : k.val < t.card then
          ∑ i ∈ Finset.univ.filter (fun i : ι => z i = (e.symm ⟨k.val, hk⟩ : E)), w i
        else 0
      let z' : Fin N → E := fun k =>
        if hk : k.val < t.card then (e.symm ⟨k.val, hk⟩ : E) else x0
      refine ⟨(w', z'), ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · intro k
        dsimp only [w']
        split_ifs
        · exact Finset.sum_nonneg fun i _ => hw0 i
        · exact le_rfl
      · have hsum_split : (∑ k : Fin N, w' k) =
            ∑ j : Fin t.card,
              ∑ i ∈ Finset.univ.filter (fun i : ι => z i = (e.symm j : E)), w i := by
          rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
            (p := fun k : Fin N => k.val < t.card)]
          have hzero : (∑ k ∈ Finset.univ.filter (fun k : Fin N => ¬ k.val < t.card), w' k) = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            have hnk : ¬ k.val < t.card := (Finset.mem_filter.mp hk).2
            simp [w', hnk]
          rw [hzero, add_zero]
          refine Finset.sum_bij (fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2⟩)
            (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
          · intro k1 _ k2 _ h
            exact Fin.ext (congrArg (Fin.val : Fin t.card → ℕ) h)
          · intro j _
            refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hcard⟩, ?_, by ext; rfl⟩
            simp [j.isLt]
          · intro k hk
            have hlt : k.val < t.card := (Finset.mem_filter.mp hk).2
            simp [w', hlt]
        rw [hsum_split]
        have hfiber : (∑ j : Fin t.card,
              ∑ i ∈ Finset.univ.filter (fun i : ι => z i = (e.symm j : E)), w i) =
            ∑ i : ι, w i := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun i : ι => e ⟨z i, hzt i⟩)
            (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun j _ => ?_
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · intro h
            have hsub : (⟨z i, hzt i⟩ : t) = e.symm j := by ext; exact h
            exact (Equiv.eq_symm_apply e).mp hsub
          · intro h
            have hsub : (⟨z i, hzt i⟩ : t) = e.symm j := (Equiv.eq_symm_apply e).mpr h
            exact congrArg Subtype.val hsub
        rw [hfiber, hw1]
      · intro k _
        dsimp only [z']
        split_ifs with hk
        · exact hts (e.symm ⟨k.val, hk⟩).2
        · exact hx0
      · dsimp only [comb]
        have hsum_split : (∑ k : Fin N, w' k • z' k) =
            ∑ j : Fin t.card,
              (∑ i ∈ Finset.univ.filter (fun i : ι => z i = (e.symm j : E)), w i) •
                (e.symm j : E) := by
          rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
            (p := fun k : Fin N => k.val < t.card)]
          have hzero : (∑ k ∈ Finset.univ.filter (fun k : Fin N => ¬ k.val < t.card),
              w' k • z' k) = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            have hnk : ¬ k.val < t.card := (Finset.mem_filter.mp hk).2
            simp [w', hnk]
          rw [hzero, add_zero]
          refine Finset.sum_bij (fun k hk => ⟨k.val, (Finset.mem_filter.mp hk).2⟩)
            (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
          · intro k1 _ k2 _ h
            exact Fin.ext (congrArg (Fin.val : Fin t.card → ℕ) h)
          · intro j _
            refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hcard⟩, ?_, by ext; rfl⟩
            simp [j.isLt]
          · intro k hk
            have hlt : k.val < t.card := (Finset.mem_filter.mp hk).2
            simp [w', z', hlt]
        rw [hsum_split]
        have hfiber : (∑ j : Fin t.card,
              (∑ i ∈ Finset.univ.filter (fun i : ι => z i = (e.symm j : E)), w i) •
                (e.symm j : E)) = ∑ i : ι, w i • z i := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := fun i : ι => e ⟨z i, hzt i⟩)
            (fun _ _ => Finset.mem_univ _)]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_smul]
          refine Finset.sum_congr ?_ ?_
          · ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · intro h
              have hsub : (⟨z i, hzt i⟩ : t) = e.symm j := by ext; exact h
              exact (Equiv.eq_symm_apply e).mp hsub
            · intro h
              have hsub : (⟨z i, hzt i⟩ : t) = e.symm j := (Equiv.eq_symm_apply e).mpr h
              exact congrArg Subtype.val hsub
          · intro i hi
            have hsub : (⟨z i, hzt i⟩ : t) = e.symm j :=
              (Equiv.eq_symm_apply e).mpr (Finset.mem_filter.mp hi).2
            rw [← congrArg Subtype.val hsub]
        rw [hfiber, hsum]
    · rintro _ ⟨⟨w, z⟩, ⟨hw, hz⟩, rfl⟩
      exact (convex_convexHull ℝ s).sum_mem (fun i _ => hw.1 i) hw.2
        (fun i _ => subset_convexHull ℝ s (hz i (Set.mem_univ i)))
  rw [heq]
  exact hK_compact.image hcomb_cont

private def wordCount {d s : ℕ} (u : Fin s → Fin d) (a : Fin d) : ℕ :=
  (Finset.univ.filter fun j : Fin s => u j = a).card

private lemma sum_wordCount {d s : ℕ} (u : Fin s → Fin d) :
    (∑ a : Fin d, wordCount u a) = s := by
  have h := Finset.card_eq_sum_card_fiberwise (f := u) (s := Finset.univ) (t := Finset.univ)
    (fun _ _ => Finset.mem_univ _)
  simpa [wordCount] using h.symm

private lemma perm_comp_eq_card {d s : ℕ} (u v : Fin s → Fin d) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin s) => v ∘ σ = u).card =
      if ∀ a : Fin d, wordCount u a = wordCount v a then
        ∏ a : Fin d, (wordCount u a).factorial
      else 0 := by
  classical
  by_cases hcnt : ∀ a : Fin d, wordCount u a = wordCount v a
  · rw [ite_eq_left_iff.mpr (fun h => absurd hcnt h)]
    let e : {σ : Equiv.Perm (Fin s) // v ∘ σ = u} ≃
        ∀ a : Fin d, {j : Fin s // u j = a} ≃ {j : Fin s // v j = a} :=
      { toFun := fun ⟨σ, hσ⟩ a =>
          { toFun := fun ⟨j, hj⟩ => ⟨σ j, by
              have h1 : v (σ j) = u j := congrFun hσ j
              exact h1.trans hj⟩
            invFun := fun ⟨j, hj⟩ => ⟨σ.symm j, by
              have h1 : v (σ (σ.symm j)) = u (σ.symm j) := congrFun hσ (σ.symm j)
              rw [Equiv.apply_symm_apply] at h1
              exact h1.symm.trans hj⟩
            left_inv := fun ⟨j, _⟩ => by ext; simp
            right_inv := fun ⟨j, _⟩ => by ext; simp }
        invFun := fun f =>
          ⟨{ toFun := fun j => (f (u j) ⟨j, rfl⟩).1
             invFun := fun j => ((f (v j)).symm ⟨j, rfl⟩).1
             left_inv := fun j => by
               dsimp only
               set y := f (u j) ⟨j, rfl⟩
               have hv : v y.1 = u j := y.2
               have hcast : ∀ (a b : Fin d) (hab : a = b) (k : Fin s) (hk : v k = a)
                   (hk' : v k = b),
                   ((f a).symm ⟨k, hk⟩).1 = ((f b).symm ⟨k, hk'⟩).1 := by
                 rintro a _ rfl k hk hk'
                 rfl
               rw [hcast (v y.1) (u j) hv y.1 rfl y.2]
               exact congrArg Subtype.val ((f (u j)).symm_apply_apply ⟨j, rfl⟩)
             right_inv := fun j => by
               dsimp only
               set y := (f (v j)).symm ⟨j, rfl⟩
               have hu : u y.1 = v j := y.2
               have hcast : ∀ (a b : Fin d) (hab : a = b) (k : Fin s) (hk : u k = a)
                   (hk' : u k = b),
                   (f a ⟨k, hk⟩).1 = (f b ⟨k, hk'⟩).1 := by
                 rintro a _ rfl k hk hk'
                 rfl
               rw [hcast (u y.1) (v j) hu y.1 rfl y.2]
               exact congrArg Subtype.val ((f (v j)).apply_symm_apply ⟨j, rfl⟩) },
           by
             funext j
             exact (f (u j) ⟨j, rfl⟩).2⟩
        left_inv := fun ⟨σ, hσ⟩ => by
          ext j
          rfl
        right_inv := fun f => by
          funext a
          ext ⟨j, hj⟩
          subst hj
          rfl }
    have hcard : (Finset.univ.filter fun σ : Equiv.Perm (Fin s) => v ∘ σ = u).card =
        Fintype.card {σ : Equiv.Perm (Fin s) // v ∘ σ = u} := by
      rw [Fintype.card_subtype]
    rw [hcard, Fintype.card_congr e, Fintype.card_pi]
    refine Finset.prod_congr rfl fun a _ => ?_
    have hcard_u : Fintype.card {j : Fin s // u j = a} = wordCount u a := by
      rw [Fintype.card_subtype]; rfl
    have hcard_v : Fintype.card {j : Fin s // v j = a} = wordCount v a := by
      rw [Fintype.card_subtype]; rfl
    have heq_card : Fintype.card {j : Fin s // u j = a} =
        Fintype.card {j : Fin s // v j = a} := by
      rw [hcard_u, hcard_v, hcnt a]
    have euv := Fintype.equivOfCardEq heq_card
    have eperm : ({j : Fin s // u j = a} ≃ {j : Fin s // v j = a}) ≃
        Equiv.Perm {j : Fin s // u j = a} :=
      Equiv.equivCongr (Equiv.refl _) euv.symm
    rw [Fintype.card_congr eperm, Fintype.card_perm, hcard_u]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hcnt)]
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro σ _ hσ
    apply hcnt
    intro a
    dsimp only [wordCount]
    refine Finset.card_bij (fun j _ => σ j) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      have h1 : v (σ j) = u j := congrFun hσ j
      exact h1.trans hj
    · intro j1 _ j2 _ h
      exact σ.injective h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 : v (σ (σ.symm j)) = u (σ.symm j) := congrFun hσ (σ.symm j)
      rw [Equiv.apply_symm_apply] at h1
      exact h1.symm.trans hj

private noncomputable def paramVec {n : ℕ} (t θ : Fin (n + 1) → ℝ) : Fin (n + 1) → ℂ :=
  fun a => ((Real.sqrt (max (t a) 0) : ℝ) : ℂ) * Complex.exp (Complex.I * (θ a : ℂ))

private lemma paramVec_unit {n : ℕ} {t θ : Fin (n + 1) → ℝ}
    (ht0 : ∀ a, 0 ≤ t a) (ht1 : (∑ a, t a) = 1) :
    star (paramVec t θ) ⬝ᵥ paramVec t θ = 1 := by
  simp only [dotProduct, Pi.star_apply, paramVec, star_mul', Complex.star_def,
    Complex.conj_ofReal]
  have hterm : ∀ a : Fin (n + 1),
      (Real.sqrt (max (t a) 0) : ℂ) *
        starRingEnd ℂ (Complex.exp (Complex.I * (θ a : ℂ))) *
        ((Real.sqrt (max (t a) 0) : ℂ) * Complex.exp (Complex.I * (θ a : ℂ))) =
      (t a : ℂ) := by
    intro a
    rw [max_eq_left (ht0 a)]
    have hexp : starRingEnd ℂ (Complex.exp (Complex.I * (θ a : ℂ))) *
        Complex.exp (Complex.I * (θ a : ℂ)) = 1 := by
      rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_add]
      have : -Complex.I * (θ a : ℂ) + Complex.I * (θ a : ℂ) = 0 := by ring
      rw [this, Complex.exp_zero]
    have hsq : ((Real.sqrt (t a) : ℝ) : ℂ) * ((Real.sqrt (t a) : ℝ) : ℂ) = (t a : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt (ht0 a)
    calc (Real.sqrt (t a) : ℂ) * starRingEnd ℂ (Complex.exp (Complex.I * (θ a : ℂ))) *
          ((Real.sqrt (t a) : ℂ) * Complex.exp (Complex.I * (θ a : ℂ)))
        = (starRingEnd ℂ (Complex.exp (Complex.I * (θ a : ℂ))) *
            Complex.exp (Complex.I * (θ a : ℂ))) *
          ((Real.sqrt (t a) : ℂ) * (Real.sqrt (t a) : ℂ)) := by ring
      _ = 1 * (t a : ℂ) := by rw [hexp, hsq]
      _ = (t a : ℂ) := one_mul _
  rw [Finset.sum_congr rfl fun a _ => hterm a]
  exact_mod_cast ht1

private noncomputable def designMap (n t : ℕ) (x : Fin (n + 1) → ℂ) : DesignSpace (n + 1) t :=
  fun s u v =>
    fisherDesignTensorPower (s.val + 1) (fisherDesignProjector x) u v

private noncomputable def designTarget (n t : ℕ) : DesignSpace (n + 1) t :=
  fun s u v =>
    (((Nat.choose ((n + 1) + (s.val + 1) - 1) (s.val + 1) : ℂ)⁻¹) •
      fisherDesignSymmetricProjector (n + 1) (s.val + 1)) u v

private lemma designMap_entry_expect (n t : ℕ) (s : Fin t)
    (u v : Fin (s.val + 1) → Fin (n + 1)) :
    simplexExpect n (fun p => torusExpect (n + 1) (fun θ =>
      designMap n t (paramVec p θ) s u v)) =
    designTarget n t s u v := by
  have hentry : ∀ (p θ : Fin (n + 1) → ℝ),
      designMap n t (paramVec p θ) s u v =
      ((∏ a : Fin (n + 1), (Real.sqrt (max (p a) 0)) ^ (wordCount u a + wordCount v a) : ℝ) : ℂ) *
        ∏ a : Fin (n + 1),
          Complex.exp (Complex.I * ((((wordCount u a : ℤ) - (wordCount v a : ℤ) : ℤ) : ℂ) *
            (θ a : ℂ))) := by
    intro p θ
    dsimp only [designMap, fisherDesignTensorPower, fisherDesignProjector, Matrix.of_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, paramVec]
    have hconj : ∀ a : Fin (n + 1),
        star (((Real.sqrt (max (p a) 0) : ℝ) : ℂ) * Complex.exp (Complex.I * (θ a : ℂ))) =
        ((Real.sqrt (max (p a) 0) : ℝ) : ℂ) * Complex.exp (-Complex.I * (θ a : ℂ)) := by
      intro a
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
        Complex.conj_I, Complex.conj_ofReal, mul_comm]
    simp_rw [hconj]
    have hprod_split :
        (∏ j : Fin (s.val + 1),
          ((Real.sqrt (max (p (u j)) 0) : ℂ) * Complex.exp (Complex.I * (θ (u j) : ℂ))) *
          ((Real.sqrt (max (p (v j)) 0) : ℂ) * Complex.exp (-Complex.I * (θ (v j) : ℂ)))) =
        ((∏ j : Fin (s.val + 1), (Real.sqrt (max (p (u j)) 0) : ℂ)) *
         (∏ j : Fin (s.val + 1), (Real.sqrt (max (p (v j)) 0) : ℂ))) *
        ((∏ j : Fin (s.val + 1), Complex.exp (Complex.I * (θ (u j) : ℂ))) *
         (∏ j : Fin (s.val + 1), Complex.exp (-Complex.I * (θ (v j) : ℂ)))) := by
      simp only [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => by ring
    rw [hprod_split]
    have hreal_u : (∏ j : Fin (s.val + 1), (Real.sqrt (max (p (u j)) 0) : ℂ)) =
        ∏ a : Fin (n + 1), (Real.sqrt (max (p a) 0) : ℂ) ^ wordCount u a := by
      rw [← Finset.prod_fiberwise_of_maps_to (g := u) (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun a _ => ?_
      have hcongr : (∏ j ∈ Finset.univ.filter (fun j => u j = a),
          (Real.sqrt (max (p (u j)) 0) : ℂ)) =
          ∏ _j ∈ Finset.univ.filter (fun j => u j = a),
          (Real.sqrt (max (p a) 0) : ℂ) :=
        Finset.prod_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
      rw [hcongr, Finset.prod_const]
      rfl
    have hreal_v : (∏ j : Fin (s.val + 1), (Real.sqrt (max (p (v j)) 0) : ℂ)) =
        ∏ a : Fin (n + 1), (Real.sqrt (max (p a) 0) : ℂ) ^ wordCount v a := by
      rw [← Finset.prod_fiberwise_of_maps_to (g := v) (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun a _ => ?_
      have hcongr : (∏ j ∈ Finset.univ.filter (fun j => v j = a),
          (Real.sqrt (max (p (v j)) 0) : ℂ)) =
          ∏ _j ∈ Finset.univ.filter (fun j => v j = a),
          (Real.sqrt (max (p a) 0) : ℂ) :=
        Finset.prod_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
      rw [hcongr, Finset.prod_const]
      rfl
    have hexp_u : (∏ j : Fin (s.val + 1), Complex.exp (Complex.I * (θ (u j) : ℂ))) =
        ∏ a : Fin (n + 1), Complex.exp (Complex.I * ((wordCount u a : ℂ) * (θ a : ℂ))) := by
      rw [← Finset.prod_fiberwise_of_maps_to (g := u) (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun a _ => ?_
      have hcongr : (∏ j ∈ Finset.univ.filter (fun j => u j = a),
          Complex.exp (Complex.I * (θ (u j) : ℂ))) =
          ∏ _j ∈ Finset.univ.filter (fun j => u j = a),
          Complex.exp (Complex.I * (θ a : ℂ)) :=
        Finset.prod_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
      rw [hcongr, Finset.prod_const, ← Complex.exp_nat_mul]
      congr 1
      dsimp only [wordCount]
      ring
    have hexp_v : (∏ j : Fin (s.val + 1), Complex.exp (-Complex.I * (θ (v j) : ℂ))) =
        ∏ a : Fin (n + 1), Complex.exp (-Complex.I * ((wordCount v a : ℂ) * (θ a : ℂ))) := by
      rw [← Finset.prod_fiberwise_of_maps_to (g := v) (fun _ _ => Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun a _ => ?_
      have hcongr : (∏ j ∈ Finset.univ.filter (fun j => v j = a),
          Complex.exp (-Complex.I * (θ (v j) : ℂ))) =
          ∏ _j ∈ Finset.univ.filter (fun j => v j = a),
          Complex.exp (-Complex.I * (θ a : ℂ)) :=
        Finset.prod_congr rfl fun j hj => by rw [(Finset.mem_filter.mp hj).2]
      rw [hcongr, Finset.prod_const, ← Complex.exp_nat_mul]
      congr 1
      dsimp only [wordCount]
      ring
    rw [hreal_u, hreal_v, hexp_u, hexp_v, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    congr 1
    · push_cast
      refine Finset.prod_congr rfl fun a _ => by rw [pow_add]
    · refine Finset.prod_congr rfl fun a _ => ?_
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
  simp_rw [hentry, torusExpect_mul_const, torusExpect_prod_exp]
  by_cases hcnt : ∀ a : Fin (n + 1), wordCount u a = wordCount v a
  · have hk0 : ∀ a : Fin (n + 1), (wordCount u a : ℤ) - (wordCount v a : ℤ) = 0 := fun a => by
      rw [hcnt a, sub_self]
    simp only [hk0, forall_const, ite_true, mul_one]
    have hpow : ∀ p : Fin (n + 1) → ℝ,
        (∀ a, 0 ≤ p a) →
        (∏ a : Fin (n + 1), (Real.sqrt (max (p a) 0)) ^ (wordCount u a + wordCount v a)) =
        ∏ a : Fin (n + 1), p a ^ wordCount u a := by
      intro p hp
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [← hcnt a, max_eq_left (hp a), ← two_mul, pow_mul, Real.sq_sqrt (hp a)]
    have hsimplex_eq :
        simplexExpect n (fun p => ((∏ a : Fin (n + 1),
          (Real.sqrt (max (p a) 0)) ^ (wordCount u a + wordCount v a) : ℝ) : ℂ)) =
        ((simplexExpect n (fun p => ∏ a : Fin (n + 1), p a ^ wordCount u a) : ℝ) : ℂ) := by
      have hmap := simplexExpect_map Complex.ofRealCLM n
        (f := fun p : Fin (n + 1) → ℝ =>
          ∏ a : Fin (n + 1), (Real.sqrt (max (p a) 0)) ^ (wordCount u a + wordCount v a))
        (by fun_prop)
      change simplexExpect n (fun p => Complex.ofRealCLM
        (∏ a : Fin (n + 1), (Real.sqrt (max (p a) 0)) ^ (wordCount u a + wordCount v a))) = _
      rw [← hmap]
      change ((simplexExpect n (fun p => ∏ a : Fin (n + 1),
        (Real.sqrt (max (p a) 0)) ^ (wordCount u a + wordCount v a)) : ℝ) : ℂ) = _
      congr 1
      have hnonneg : ∀ (m : ℕ) (f g : (Fin (m + 1) → ℝ) → ℝ),
          (∀ p, (∀ a, 0 ≤ p a) → f p = g p) → simplexExpect m f = simplexExpect m g := by
        intro m
        induction m with
        | zero =>
          intro f g hfg
          exact hfg (fun _ => 1) (fun _ => zero_le_one)
        | succ m ihm =>
          intro f g hfg
          simp only [simplexExpect, smul_eq_mul]
          congr 1
          refine intervalIntegral.integral_congr fun u hu => ?_
          rw [Set.uIcc_of_le zero_le_one] at hu
          congr 1
          refine ihm _ _ fun t ht => hfg _ fun j => Fin.cases hu.1 (fun i =>
            mul_nonneg (sub_nonneg.mpr hu.2) (ht i)) j
      exact hnonneg n _ _ hpow
    rw [hsimplex_eq, simplexExpect_prod_pow, sum_wordCount]
    dsimp only [designTarget, Matrix.smul_apply, fisherDesignSymmetricProjector, Matrix.of_apply,
      smul_eq_mul]
    have hsum_perm : (∑ σ : Equiv.Perm (Fin (s.val + 1)), if v ∘ σ = u then (1 : ℂ) else 0) =
        ((∏ a : Fin (n + 1), (wordCount u a).factorial : ℕ) : ℂ) := by
      rw [Finset.sum_boole]
      have hc := perm_comp_eq_card u v
      rw [ite_eq_left_iff.mpr (fun h => absurd hcnt h)] at hc
      exact_mod_cast hc
    rw [hsum_perm]
    have hchoose : ((Nat.choose (n + 1 + (s.val + 1) - 1) (s.val + 1) : ℂ) *
        ((s.val + 1).factorial : ℂ) * (n.factorial : ℂ)) =
        (((n + (s.val + 1)).factorial : ℂ)) := by
      have hnat : Nat.choose (n + (s.val + 1)) (s.val + 1) *
          (s.val + 1).factorial * n.factorial = (n + (s.val + 1)).factorial := by
        have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left (s.val + 1) n)
        simpa [Nat.add_sub_cancel] using h
      have hsub : n + 1 + (s.val + 1) - 1 = n + (s.val + 1) := by omega
      rw [hsub]
      exact_mod_cast hnat
    have hne1 : ((Nat.choose (n + 1 + (s.val + 1) - 1) (s.val + 1) : ℂ)) ≠ 0 := by
      have hle : s.val + 1 ≤ n + 1 + (s.val + 1) - 1 := by omega
      exact_mod_cast (Nat.choose_pos hle).ne'
    have hne2 : (((s.val + 1).factorial : ℂ)) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (s.val + 1)
    have hne3 : (((n + (s.val + 1)).factorial : ℂ)) ≠ 0 := by
      exact_mod_cast Nat.factorial_ne_zero (n + (s.val + 1))
    push_cast
    field_simp [hne1, hne2, hne3]
    rw [← hchoose]
    ring
  · have hnk0 : ¬ ∀ a : Fin (n + 1), (wordCount u a : ℤ) - (wordCount v a : ℤ) = 0 := by
      intro h
      apply hcnt
      intro a
      have ha := h a
      omega
    simp only [hnk0, ite_false, mul_zero, simplexExpect_const]
    dsimp only [designTarget, Matrix.smul_apply, fisherDesignSymmetricProjector, Matrix.of_apply,
      smul_eq_mul]
    have hsum_perm : (∑ σ : Equiv.Perm (Fin (s.val + 1)), if v ∘ σ = u then (1 : ℂ) else 0) = 0 := by
      rw [Finset.sum_boole]
      have hc := perm_comp_eq_card u v
      rw [ite_eq_right_iff.mpr (fun h => absurd h hcnt)] at hc
      exact_mod_cast hc
    rw [hsum_perm, zero_div, mul_zero]

private lemma jointExpect_map {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (L : E →L[ℝ] F) (n : ℕ) {f : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → E}
    (hf : Continuous (fun p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) => f p.1 p.2)) :
    L (simplexExpect n (fun p => torusExpect (n + 1) (f p))) =
      simplexExpect n (fun p => torusExpect (n + 1) (fun θ => L (f p θ))) := by
  rw [simplexExpect_map L n (continuous_torusExpect (n + 1) hf)]
  congr 1
  funext p
  exact torusExpect_map L (n + 1) (hf.comp (continuous_const.prodMk continuous_id))

private lemma jointExpect_sub_const (c : ℝ) (n : ℕ)
    (g : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) → ℝ)
    (hg : Continuous (fun p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) => g p.1 p.2)) :
    simplexExpect n (fun p => torusExpect (n + 1) (fun θ => g p θ - c)) =
      simplexExpect n (fun p => torusExpect (n + 1) (g p)) - c := by
  have htor : ∀ p : Fin (n + 1) → ℝ,
      torusExpect (n + 1) (fun θ => g p θ - c) = torusExpect (n + 1) (g p) - c := fun p =>
    torusExpect_sub_const c (n + 1) (g p) (hg.comp (continuous_const.prodMk continuous_id))
  have hfun : (fun p => torusExpect (n + 1) (fun θ => g p θ - c)) =
      (fun p => torusExpect (n + 1) (g p) - c) := funext htor
  rw [hfun]
  exact simplexExpect_sub_const c n (fun p => torusExpect (n + 1) (g p))
    (continuous_torusExpect (n + 1) hg)

private lemma exists_projective_design (d t : ℕ) (hd : 1 ≤ d) :
    ∃ (m : ℕ) (w : Fin m → ℝ) (φ : Fin m → Fin d → ℂ),
      FisherExactProjectiveDesign d t w φ := by
  classical
  cases d with
  | zero => omega
  | succ n =>
    let unitSphere : Set (Fin (n + 1) → ℂ) := {x | star x ⬝ᵥ x = 1}
    let S : Set (DesignSpace (n + 1) t) := designMap n t '' unitSphere
    have hmap_cont : Continuous (designMap n t) := by
      rw [continuous_pi_iff]
      intro s
      rw [continuous_pi_iff]
      intro u
      rw [continuous_pi_iff]
      intro v
      dsimp only [designMap, fisherDesignTensorPower, fisherDesignProjector, Matrix.of_apply,
        Matrix.vecMulVec_apply, Pi.star_apply]
      exact continuous_finsetProd Finset.univ fun j _ =>
        (continuous_apply (u j)).mul (continuous_star.comp (continuous_apply (v j)))
    have hS_compact : IsCompact S := by
      have hsph : IsCompact unitSphere := by
        have hsub : unitSphere ⊆ Set.pi Set.univ (fun _ => Metric.closedBall (0 : ℂ) 1) := by
          intro x hx a _
          rw [Metric.mem_closedBall, dist_zero_right]
          have hnorm_sum : (∑ i : Fin (n + 1), ‖x i‖ ^ 2) = 1 := by
            have hre := congrArg Complex.re hx
            simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.re_sum,
              Complex.one_re] at hre
            have hterm : ∀ i : Fin (n + 1), ((starRingEnd ℂ) (x i) * x i).re = ‖x i‖ ^ 2 := by
              intro i
              rw [Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
            simpa [hterm] using hre
          have hle : ‖x a‖ ^ 2 ≤ 1 := by
            calc ‖x a‖ ^ 2 ≤ ∑ i : Fin (n + 1), ‖x i‖ ^ 2 :=
                  Finset.single_le_sum (f := fun i : Fin (n + 1) => ‖x i‖ ^ 2)
                    (fun i _ => sq_nonneg _) (Finset.mem_univ a)
              _ = 1 := hnorm_sum
          nlinarith [norm_nonneg (x a)]
        have hclosed : IsClosed unitSphere := by
          have hc : Continuous (fun x : Fin (n + 1) → ℂ => star x ⬝ᵥ x) := by
            simp only [dotProduct, Pi.star_apply]
            exact continuous_finsetSum Finset.univ fun i _ =>
              (continuous_star.comp (continuous_apply i)).mul (continuous_apply i)
          exact isClosed_eq hc continuous_const
        exact (isCompact_univ_pi fun _ => isCompact_closedBall 0 1).of_isClosed_subset hclosed hsub
      exact hsph.image hmap_cont
    have hS_ne : S.Nonempty := by
      refine ⟨designMap n t (Pi.single 0 1), Pi.single 0 1, ?_, rfl⟩
      simp [unitSphere, dotProduct, Pi.single_apply]
    have hK_compact : IsCompact (convexHull ℝ S) :=
      isCompact_convexHull_of_isCompact hS_compact hS_ne
    have hmem : designTarget n t ∈ convexHull ℝ S := by
      by_contra hnot
      obtain ⟨L, c, hLp, hLK⟩ := geometric_hahn_banach_point_closed
        (convex_convexHull ℝ S) hK_compact.isClosed hnot
      have hparam_cont : Continuous (fun p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) =>
          designMap n t (paramVec p.1 p.2)) := by
        have h1 : Continuous (fun p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) =>
            paramVec p.1 p.2) := by
          rw [continuous_pi_iff]
          intro a
          dsimp only [paramVec]
          fun_prop
        exact hmap_cont.comp h1
      have hvec_eq : simplexExpect n (fun p => torusExpect (n + 1) (fun θ =>
          designMap n t (paramVec p θ))) = designTarget n t := by
        funext s u v
        let ev : DesignSpace (n + 1) t →L[ℝ] ℂ :=
          { toLinearMap :=
              { toFun := fun M => M s u v
                map_add' := fun _ _ => rfl
                map_smul' := fun _ _ => rfl }
            cont := ((continuous_apply v).comp ((continuous_apply u).comp (continuous_apply s))) }
        have h1 := jointExpect_map ev n (f := fun p θ => designMap n t (paramVec p θ)) hparam_cont
        exact h1.trans (designMap_entry_expect n t s u v)
      have hL_cont : Continuous (fun p : (Fin (n + 1) → ℝ) × (Fin (n + 1) → ℝ) =>
          L (designMap n t (paramVec p.1 p.2))) :=
        L.continuous.comp hparam_cont
      have hL_eq : simplexExpect n (fun p => torusExpect (n + 1) (fun θ =>
          L (designMap n t (paramVec p θ)))) = L (designTarget n t) := by
        rw [← hvec_eq]
        exact (jointExpect_map L n (f := fun p θ => designMap n t (paramVec p θ)) hparam_cont).symm
      have hdiff_pos : 0 < simplexExpect n (fun p => torusExpect (n + 1) (fun θ =>
          L (designMap n t (paramVec p θ)) - c)) := by
        refine simplexExpect_pos n ?_ ?_
        · exact continuous_torusExpect (n + 1)
            (g := fun p θ => L (designMap n t (paramVec p θ)) - c)
            (hL_cont.sub continuous_const)
        · intro p hp0 hp1
          refine torusExpect_pos (n + 1)
            (show Continuous (fun θ : Fin (n + 1) → ℝ =>
              L (designMap n t (paramVec p θ)) - c) from
              (hL_cont.comp (continuous_const.prodMk continuous_id)).sub continuous_const) ?_
          intro θ
          have hmemS : designMap n t (paramVec p θ) ∈ convexHull ℝ S :=
            subset_convexHull ℝ S ⟨paramVec p θ, paramVec_unit hp0 hp1, rfl⟩
          linarith [hLK _ hmemS]
      have hsub_eq : simplexExpect n (fun p => torusExpect (n + 1) (fun θ =>
          L (designMap n t (paramVec p θ)) - c)) =
          simplexExpect n (fun p => torusExpect (n + 1) (fun θ =>
            L (designMap n t (paramVec p θ)))) - c :=
        jointExpect_sub_const c n (fun p θ => L (designMap n t (paramVec p θ))) hL_cont
      rw [hsub_eq, hL_eq] at hdiff_pos
      linarith
    rw [mem_convexHull_iff_exists_fintype] at hmem
    rcases hmem with ⟨ι, hι, w0, z0, hw0_nn, hw0_sum, hz0_mem, hsum0⟩
    let posFinset : Finset ι := Finset.univ.filter fun i : ι => 0 < w0 i
    let m := posFinset.card
    have hcard_eq : Fintype.card posFinset = m := Fintype.card_coe posFinset
    let eqv' : Fin m ≃ posFinset := (finCongr hcard_eq.symm).trans (Fintype.equivFin posFinset).symm
    have hchoose : ∀ j : Fin m, ∃ x : Fin (n + 1) → ℂ,
        star x ⬝ᵥ x = 1 ∧ designMap n t x = z0 (eqv' j).1 := fun j =>
      hz0_mem (eqv' j).1
    choose φ hφ_unit hφ_eq using hchoose
    let w : Fin m → ℝ := fun j => w0 (eqv' j).1
    refine ⟨m, w, φ, ?_, ?_, hφ_unit, ?_⟩
    · intro j
      exact (Finset.mem_filter.mp (eqv' j).2).2
    · have h1 : (∑ j : Fin m, w j) = ∑ i ∈ posFinset, w0 i := by
        rw [Fintype.sum_equiv eqv' w (fun i : posFinset => w0 i.1) (fun _ => rfl)]
        exact Finset.sum_coe_sort posFinset w0
      rw [h1, ← hw0_sum]
      refine Finset.sum_subset (Finset.filter_subset _ _) ?_
      intro i _ hi
      have hle : w0 i ≤ 0 := not_lt.mp (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
      exact le_antisymm hle (hw0_nn i)
    · intro s hs1 hst
      obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
      have hs'_lt : s' < t := by omega
      ext u v
      have hpt := congrFun (congrFun (congrFun hsum0 ⟨s', hs'_lt⟩) u) v
      have hpt' : (∑ i : ι, (w0 i : ℂ) * z0 i ⟨s', hs'_lt⟩ u v) =
          designTarget n t ⟨s', hs'_lt⟩ u v := by
        simpa [Finset.sum_apply, Pi.smul_apply, Complex.real_smul] using hpt
      have hrestrict : (∑ j : Fin m, (w j : ℂ) *
            fisherDesignTensorPower (s' + 1) (fisherDesignProjector (φ j)) u v) =
          ∑ i : ι, (w0 i : ℂ) * z0 i ⟨s', hs'_lt⟩ u v := by
        have hstep1 : (∑ j : Fin m, (w j : ℂ) *
              fisherDesignTensorPower (s' + 1) (fisherDesignProjector (φ j)) u v) =
            ∑ i ∈ posFinset, (w0 i : ℂ) * z0 i ⟨s', hs'_lt⟩ u v := by
          have hcongr : ∀ j : Fin m, (w j : ℂ) *
              fisherDesignTensorPower (s' + 1) (fisherDesignProjector (φ j)) u v =
              (w0 (eqv' j).1 : ℂ) * z0 (eqv' j).1 ⟨s', hs'_lt⟩ u v := fun j => by
            have h := congrFun (congrFun (congrFun (hφ_eq j) ⟨s', hs'_lt⟩) u) v
            exact congrArg ((w0 (eqv' j).1 : ℂ) * ·) h
          simp_rw [hcongr]
          rw [Fintype.sum_equiv eqv' _ (fun i : posFinset => (w0 i.1 : ℂ) * z0 i.1 ⟨s', hs'_lt⟩ u v)
            (fun _ => rfl)]
          exact Finset.sum_coe_sort posFinset (fun i : ι => (w0 i : ℂ) * z0 i ⟨s', hs'_lt⟩ u v)
        rw [hstep1]
        refine Finset.sum_subset (Finset.filter_subset _ _) ?_
        intro i _ hi
        have hle : w0 i ≤ 0 := not_lt.mp (fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩))
        have hzero : w0 i = 0 := le_antisymm hle (hw0_nn i)
        simp [hzero]
      simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, designTarget] using
        hrestrict.trans hpt'

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨fun d k => sInf (fisherDesignDirectionalValues d (2 * k)), ?_⟩
  intro d k hd hk
  have hbdd : BddBelow (fisherDesignDirectionalValues d (2 * k)) := by
    refine ⟨0, ?_⟩
    rintro r ⟨m, w, φ, ψ, ν, hdes, _, _, _, rfl⟩
    dsimp only [fisherDesignNormalizedForm]
    refine Finset.sum_nonneg fun i _ => ?_
    split_ifs with hpos
    · have hwi : 0 ≤ w i := le_of_lt (hdes.1 i)
      positivity
    · exact le_rfl
  have hne : (fisherDesignDirectionalValues d (2 * k)).Nonempty := by
    obtain ⟨m, w, φ, hdes⟩ := exists_projective_design d (2 * k) (by omega)
    let ψ : Fin d → ℂ := Pi.single ⟨0, by omega⟩ 1
    let ν : Fin d → ℂ := Pi.single ⟨1, by omega⟩ 1
    refine ⟨fisherDesignNormalizedForm w φ ψ ν, m, w, φ, ψ, ν, hdes, ?_, ?_, ?_, rfl⟩
    · simp [ψ, dotProduct, Pi.single_apply]
    · simp [ν, dotProduct, Pi.single_apply]
    · simp [ψ, ν, dotProduct, Pi.single_apply]
  refine ⟨fun r hr => csInf_le hbdd hr, fun ε hε => ?_⟩
  exact exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hε)
