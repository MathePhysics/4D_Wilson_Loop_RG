module

public import CoreLean.WilsonLoop.Core.ConstraintFieldNear
public import CoreLean.WilsonLoop.Core.PrincipalConstraintNearOne

/-!
# The constraint field is holomorphic in data near `1`

Core, `eq:constraint-field`, `eq:block-mean-factor`: the constraint field of two families of data at a bond `c'` reads, besides the values at `c'`, the data of the layer below in the blocks of the ends of `c'`, through the mean transports. If these are near `1` at a point, and the two values at `c'` are near each other, the field is holomorphic there. Nothing is asked of the group in which the data have their values.

* `RelativeAverage.analyticAt_trans_near_one`: the mean transports of a configuration near `1` in a block.
* `RetainedGauge.exists_analyticAt_principalConstraintField`: **the constraint field**.
-/

@[expose] public section

open Filter
open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean

open LatticePaths BlockPaths MeanTransports AxialReference AxialStraightLattice Transports WilsonLoop

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The mean transports of a family of configurations near `1` are holomorphic** (Core, `lem:moved-transports`(ii) at the trivial configuration), and within `2048(h + 1)δ` of `1`, for a configuration which is holomorphic and within `δ` of `1` on the bonds of the block of half-width `h` about `y`. -/
theorem RelativeAverage.analyticAt_trans_near_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ} [NeZero n] {h : ℕ} {V : E → Config N n} {e₀ : E} {y : Site n} {δ : ℝ} (hn : 4 * h + 2 ≤ n) (hδ : 0 ≤ δ) (hδc : (h + 1) * δ ≤ 1 / 131072)
    (hV : ∀ μ z, Bm y h z → Bm y h (z + unit n μ) → AnalyticAt ℂ (fun e ↦ (V e μ z : Mat)) e₀ ∧ ‖(V e₀ μ z : Mat) - 1‖ ≤ δ) (x : Pts h) :
    AnalyticAt ℂ (fun e ↦ (trans (V e) y h x : Mat)) e₀ ∧ ‖(trans (V e₀) y h x : Mat) - 1‖ ≤ 2048 * (h + 1) * δ := by
  classical
  -- the configuration on the block, continued by `1`
  obtain ⟨W, hW⟩ : ∃ W : E → Config N n, W = fun e μ z ↦ if Bm y h z ∧ Bm y h (z + unit n μ) then V e μ z else 1 := ⟨_, rfl⟩
  have hVW (e : E) : trans (V e) y h x = trans (W e) y h x := trans_local hn (fun μ z hz hz' ↦ by rw [hW]; exact (ite_eq_left ⟨hz, hz'⟩).symm) x
  have hWa (μ : Fin 4) (z : Site n) : AnalyticAt ℂ (fun e ↦ (W e μ z : Mat)) e₀ ∧ ‖(W e₀ μ z : Mat) - 1‖ ≤ δ := by
    rw [hW]
    by_cases hz : Bm y h z ∧ Bm y h (z + unit n μ)
    · simp only [hz, and_self, ↓reduceIte]
      exact hV μ z hz.1 hz.2
    · simp only [hz, ↓reduceIte]
      exact ⟨analyticAt_const, by rw [Units.val_one, sub_self, norm_zero]; exact hδ⟩
  simp only [hVW]
  have hh : (0 : ℝ) ≤ h := Nat.cast_nonneg h
  obtain ⟨t, ht'⟩ : ∃ t : ℝ, t = (h + 1) * δ := ⟨_, rfl⟩
  have ht : 0 ≤ t := by rw [ht']; positivity
  have hδt : δ ≤ t := by
    rw [ht']
    exact le_mul_of_one_le_left hδ (by linarith only [hh])
  rw [← ht'] at hδc
  have hδ₁ : δ ≤ 1 / 2 := by linarith only [hδt, hδc]
  -- the transports along the paths
  have hhol (Γ : Ords (offP h x)) : ‖(holG (W e₀) y h x Γ : Mat) - 1‖ ≤ 16 * t := by
    refine (Config.norm_hol_sub_one_le_exp (S := fun _ ↦ True) (a := 2 * δ) (fun σ w _ _ ↦ ?_) (fun _ _ ↦ ⟨trivial, trivial⟩)).trans ?_
    · have h₁ := (hWa σ w).2
      have h₂ := Real.add_one_le_exp (2 * δ)
      exact ⟨by linarith only [h₁, h₂, hδ], (Units.norm_inv_sub_one_le_two_mul _ h₁ hδ₁).trans (by linarith only [h₂])⟩
    · have h₁ : ((stair y (offP h x) (ordG h x Γ) 0).length : ℝ) ≤ 4 * h := by exact_mod_cast length_stairG h y x Γ
      have h₂ : ((stair y (offP h x) (ordG h x Γ) 0).length : ℝ) * (2 * δ) ≤ 8 * t := by
        have h₃ := mul_le_mul_of_nonneg_right h₁ (mul_nonneg zero_le_two hδ)
        have h₄ : 8 * t = 4 * h * (2 * δ) + 8 * δ := by rw [ht']; ring
        linarith only [h₃, h₄, hδ]
      have h₃ := Real.exp_bound_div_one_sub_of_interval (x := 8 * t) (by positivity) (by linarith only [hδc])
      have h₄ : 1 / (1 - 8 * t) ≤ 1 + 16 * t := by
        rw [div_le_iff₀ (by linarith only [hδc])]
        have h₅ : t * (128 * t) ≤ t * 1 := mul_le_mul_of_nonneg_left (by linarith only [hδc]) ht
        linarith only [h₅, ht]
      have h₅ := Real.exp_le_exp.2 h₂
      linarith only [h₃, h₄, h₅]
  have hquot (i : Fin (nG h x)) : ‖((holG (W e₀) y h x (enumG h x i) * (holG (W e₀) y h x (firstG h x))⁻¹ : GLN) : Mat) - 1‖ ≤ 64 * t := by
    have h₂ := hhol (enumG h x i)
    have h₅ := Units.norm_inv_sub_one_le_two_mul _ (hhol (firstG h x)) (by linarith only [hδc])
    have h₆ := one_add_norm_mul_sub_one (holG (W e₀) y h x (enumG h x i) : Mat) ((holG (W e₀) y h x (firstG h x))⁻¹ : GLN)
    rw [Units.val_mul]
    have h₇ := mul_le_mul (add_le_add_right h₂ 1) (add_le_add_right h₅ 1) (by positivity) (by positivity)
    have h₈ : t * (512 * t) ≤ t * 1 := mul_le_mul_of_nonneg_left (by linarith only [hδc]) ht
    linarith only [h₆, h₇, h₈, ht]
  have hexp (i : Fin (nG h x)) : ‖expsG (W e₀) y h x i‖ ≤ 128 * t := by
    unfold expsG
    rw [norm_smul, norm_div, norm_one, Complex.norm_I, div_one, one_mul]
    exact (RegularAverages.norm_LogM_le ((hquot i).trans (by linarith only [hδc]))).trans (by linarith only [hquot i])
  have hsup : ‖expsG (W e₀) y h x‖ < 1 / 512 :=
    ((pi_norm_le_iff_of_nonneg (by positivity)).2 hexp).trans_lt (by linarith only [hδc])
  refine ⟨trans_analyticAt W (fun μ z ↦ (hWa μ z).1) y h x (fun i ↦ (hquot i).trans_lt (by linarith only [hδc])) hsup, ?_⟩
  have h512 (i : Fin (nG h x)) : ‖expsG (W e₀) y h x i‖ ≤ 1 / 512 := (hexp i).trans (by linarith only [hδc])
  have hZ : ‖meanV (expsG (W e₀) y h x)‖ ≤ 2 * (128 * t) := norm_meanV_le (card_ords_pos _) h512 _ hexp
  have h₂ := hhol (firstG h x)
  unfold trans mean
  have h₃ : ‖(expU (Complex.I • meanV (expsG (W e₀) y h x)) : Mat) - 1‖ ≤ 512 * t :=
    (norm_expU_I_smul_sub_one_le_two_mul (hZ.trans (by linarith only [hδc]))).trans (by linarith only [hZ])
  have h₄ := one_add_norm_mul_sub_one (expU (Complex.I • meanV (expsG (W e₀) y h x)) : Mat) (holG (W e₀) y h x (firstG h x))
  rw [Units.val_mul, mul_assoc, ← ht']
  have h₇ := mul_le_mul (add_le_add_right h₃ 1) (add_le_add_right h₂ 1) (by positivity) (by positivity)
  have h₈ : t * (8192 * t) ≤ t * 1 := mul_le_mul_of_nonneg_left (by linarith only [hδc]) ht
  linarith only [h₄, h₇, h₈, ht]

namespace RetainedGauge

open Lattices SeqDom SequenceAverages SequenceIndex RetainedVariational MultiscaleAverages

/-- **The constraint field is holomorphic in data near `1`** (Core, `eq:constraint-field`): there is `c > 0`, depending on `L` and `K` only, such that the field `𝖻(V, V₀)(c')` of two families of data is holomorphic at a point, if the data are so on the bonds which the field reads, there within `δ ≤ c` of `1` on those of the layer below, with `‖V(c')‖‖V(c')⁻¹‖ ≤ K` and `‖V(c')V₀(c')⁻¹ - 1‖ ≤ c`. -/
theorem exists_analyticAt_principalConstraintField [NeZero N] (L : ℕ) {K : ℝ} (hK : 1 ≤ K) :
    ∃ c > (0 : ℝ), ∀ (S : SeqDom), S.L = L → ∀ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (V V₀ : E → LBond S → GLN) (e₀ : E) (c' : LBond S) {δ : ℝ}, 0 ≤ δ → δ ≤ c →
      (∀ b, criticalRegularConstraintUses S c' b → AnalyticAt ℂ (fun e ↦ (V e b : Mat)) e₀ ∧ AnalyticAt ℂ (fun e ↦ (V₀ e b : Mat)) e₀) →
      (∀ b, criticalRegularConstraintUses S c' b → b ≠ c' → ‖(V e₀ b : Mat) - 1‖ ≤ δ ∧ ‖(V₀ e₀ b : Mat) - 1‖ ≤ δ) →
      ‖(V e₀ c' : Mat)‖ * ‖((V e₀ c')⁻¹ : GLN).val‖ ≤ K → ‖((V e₀ c' * (V₀ e₀ c')⁻¹ : GLN) : Mat) - 1‖ ≤ c →
      AnalyticAt ℂ (fun e ↦ principalConstraintField S (V e) (V₀ e) c') e₀ := by
  have hL₀ : (0 : ℝ) ≤ L := Nat.cast_nonneg L
  have hK₀ : 0 < K := one_pos.trans_le hK
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = 2048 * (L + 1) := ⟨_, rfl⟩
  have hA₁ : 2048 ≤ A := by linarith only [hA, hL₀]
  have hA₀ : 0 < A := by linarith only [hA₁]
  refine ⟨1 / (1024 * (A * K)), by positivity, fun S hL E _ _ V V₀ e₀ c' δ hδ hδc han hnear hVK hη ↦ ?_⟩
  have hδA : 1024 * (K * (A * δ)) ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hδc
    linarith only [hδc]
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = A * δ := ⟨_, rfl⟩
  have hD₀ : 0 ≤ D := by rw [hD]; positivity
  rw [← hD] at hδA
  have hDK : D ≤ K * D := le_mul_of_one_le_left hD₀ hK
  -- the transports
  have hT (V : E → LBond S → GLN) (han : ∀ b, criticalRegularConstraintUses S c' b → AnalyticAt ℂ (fun e ↦ (V e b : Mat)) e₀) (hnear : ∀ b, criticalRegularConstraintUses S c' b → b ≠ c' → ‖(V e₀ b : Mat) - 1‖ ≤ δ)
      (n : ℕ) (hs : c'.scale = n + 1) (p : Tor (ellT S.L S.mT)) (hp : p = c'.val.2.1 ∨ p = S.bend c'.scale c'.val.2.1 c'.val.2.2) (hpΩ : p ∉ S.Ω (n + 1)) (x : Pts (hS S)) :
      AnalyticAt ℂ (fun e ↦ (blockTransport .mean (layerConfig S (V e) n) (up (hS S) S.mT S.k n (crd S (n + 1) p)) (hS S) x : Mat)) e₀ ∧
        ‖(blockTransport .mean (layerConfig S (V e₀) n) (up (hS S) S.mT S.k n (crd S (n + 1) p)) (hS S) x : Mat) - 1‖ ≤ D := by
    have hnk : n < S.k := by
      have h : c'.scale ≤ S.k := c'.2.1
      omega
    have hh : (hS S : ℝ) ≤ L := by
      have h := L_eq S
      exact_mod_cast (by omega : hS S ≤ L)
    have hSize := RetainedInteriorAveragesStep.level_size S hnk
    have hD' : 2048 * ((hS S : ℝ) + 1) * δ ≤ D := by
      rw [hD, hA]
      exact mul_le_mul_of_nonneg_right (by linarith only [hh]) hδ
    have key := RelativeAverage.analyticAt_trans_near_one (V := fun e ↦ layerConfig S (V e) n) (e₀ := e₀) (y := up (hS S) S.mT S.k n (crd S (n + 1) p)) (h := hS S) (δ := δ) (by omega) hδ
      (by linarith only [hD', hDK, hδA]) (fun μ z hz hz' ↦ ?_) x
    · exact ⟨key.1, key.2.trans hD'⟩
    · unfold layerConfig
      dsimp only
      split
      · rename_i hRow
        have huse : criticalRegularConstraintUses S c' ⟨(n, levelPoint S n z, μ), hRow⟩ := by
          refine Or.inr ⟨n, hs, rfl, p, hp, hpΩ, ?_⟩
          change AxialReference.Bm _ (hS S) (crd S n (levelPoint S n z)) ∧ AxialReference.Bm _ (hS S) (crd S n (levelPoint S n z) + unit _ μ)
          rw [RetainedInteriorStraddling.levelCoordinates S hnk.le]
          exact ⟨hz, hz'⟩
        refine ⟨han _ huse, hnear _ huse fun h ↦ ?_⟩
        have h₁ : n = c'.scale := congrArg LBond.scale h
        omega
      · exact ⟨analyticAt_const, by rw [Units.val_one, sub_self, norm_zero]; exact hδ⟩
  -- the factors at the two ends
  have hfac (p : Tor (ellT S.L S.mT)) (hp : p = c'.val.2.1 ∨ p = S.bend c'.scale c'.val.2.1 c'.val.2.2) :
      AnalyticAt ℂ (fun e ↦ (principalConstraintFactor S (V₀ e) (V e) c'.scale p : Mat)) e₀ ∧ ‖(principalConstraintFactor S (V₀ e₀) (V e₀) c'.scale p : Mat) - 1‖ ≤ 32 * D := by
    have h1 : ‖((1 : GLN) : Mat) - 1‖ ≤ 32 * D := by
      rw [Units.val_one, sub_self, norm_zero]
      positivity
    obtain hs | ⟨n, hs⟩ : c'.scale = 0 ∨ ∃ n, c'.scale = n + 1 := by
      cases c'.scale <;> simp
    · rw [hs]
      exact ⟨analyticAt_const, h1⟩
    have hT₁ := hT V (fun b hb ↦ (han b hb).1) (fun b hb hbc ↦ (hnear b hb hbc).1) n hs p hp
    have hT₂ := hT V₀ (fun b hb ↦ (han b hb).2) (fun b hb hbc ↦ (hnear b hb hbc).2) n hs p hp
    rw [hs]
    by_cases hpΩ : p ∈ S.Ω (n + 1)
    · simp only [principalConstraintFactor, ite_eq_left hpΩ]
      exact ⟨analyticAt_const, h1⟩
    obtain ⟨W, hW⟩ : ∃ W : E → Pts (hS S) → GLN, W = fun e x ↦ blockTransport .mean (layerConfig S (V e) n) (up (hS S) S.mT S.k n (crd S (n + 1) p)) (hS S) x *
        (blockTransport .mean (layerConfig S (V₀ e) n) (up (hS S) S.mT S.k n (crd S (n + 1) p)) (hS S) x)⁻¹ := ⟨_, rfl⟩
    have hWa (x : Pts (hS S)) : AnalyticAt ℂ (fun e ↦ (W e x : Mat)) e₀ := by
      rw [hW]
      simp only [Units.val_mul]
      exact (hT₁ hpΩ x).1.fun_mul (RelativeAverage.inv_analyticAt (hT₂ hpΩ x).1)
    have hWn (x : Pts (hS S)) : ‖(W e₀ x : Mat) - 1‖ ≤ 8 * D := by
      have h₂ := (hT₁ hpΩ x).2
      have h₅ := Units.norm_inv_sub_one_le_two_mul _ (hT₂ hpΩ x).2 (by linarith only [hDK, hδA])
      have h₆ := one_add_norm_mul_sub_one (blockTransport .mean (layerConfig S (V e₀) n) (up (hS S) S.mT S.k n (crd S (n + 1) p)) (hS S) x : Mat)
        ((blockTransport .mean (layerConfig S (V₀ e₀) n) (up (hS S) S.mT S.k n (crd S (n + 1) p)) (hS S) x)⁻¹ : GLN)
      rw [hW]
      beta_reduce
      rw [Units.val_mul]
      have h₇ := mul_le_mul (add_le_add_right h₂ 1) (add_le_add_right h₅ 1) (by positivity) (by positivity)
      have h₈ : D * (2 * D) ≤ D * 1 := mul_le_mul_of_nonneg_left (by linarith only [hDK, hδA]) hD₀
      linarith only [h₆, h₇, h₈, hD₀]
    obtain ⟨hm, hm'⟩ := analyticAt_expMeanLog_near (S := S) (W := W) (e := e₀) (η := 8 * D) hWa hWn (by positivity) (by linarith only [hDK, hδA])
    -- near the point the integral logarithm is that of the series
    have hev : ∀ᶠ e in 𝓝 e₀, principalConstraintFactor S (V₀ e) (V e) (n + 1) p = expMeanLog S (W e) := by
      have h₁ : ∀ᶠ e in 𝓝 e₀, ∀ x, ‖(W e x : Mat) - 1‖ < 1 := eventually_all.2 fun x ↦
        ((hWa x).continuousAt.sub continuousAt_const).norm.eventually_lt_const ((hWn x).trans_lt (by linarith only [hDK, hδA]))
      filter_upwards [h₁] with e he
      rw [hW] at he ⊢
      rw [principalConstraintFactor_eq_of_ratios S (V e) (V₀ e) n p he]
      simp only [constraintFactor, ite_eq_right hpΩ]
    refine ⟨hm.congr (hev.mono fun e he ↦ by beta_reduce; rw [he]), ?_⟩
    rw [hev.self_of_nhds]
    linarith only [hm']
  obtain ⟨ha₁, hn₁⟩ := hfac _ (Or.inl rfl)
  obtain ⟨ha₂, hn₂⟩ := hfac _ (Or.inr rfl)
  obtain ⟨hVa, hV₀a⟩ := han c' (Or.inl rfl)
  -- the quotient
  have hq : AnalyticAt ℂ (fun e ↦ (constraintQuotientWithFactor S (principalConstraintFactor S (V₀ e)) (V e) (V₀ e) c' : Mat)) e₀ := by
    simp only [constraintQuotientWithFactor, Units.val_mul]
    exact (((RelativeAverage.inv_analyticAt ha₁).fun_mul hVa).fun_mul ha₂).fun_mul (RelativeAverage.inv_analyticAt hV₀a)
  have hq₁ : ‖(constraintQuotientWithFactor S (principalConstraintFactor S (V₀ e₀)) (V e₀) (V₀ e₀) c' : Mat) - 1‖ < 1 := by
    obtain ⟨m₁, hm₁⟩ : ∃ m₁ : GLN, m₁ = principalConstraintFactor S (V₀ e₀) (V e₀) c'.scale c'.val.2.1 := ⟨_, rfl⟩
    obtain ⟨m₂, hm₂⟩ : ∃ m₂ : GLN, m₂ = principalConstraintFactor S (V₀ e₀) (V e₀) c'.scale (S.bend c'.scale c'.val.2.1 c'.val.2.2) := ⟨_, rfl⟩
    rw [← hm₁] at hn₁
    rw [← hm₂] at hn₂
    have hquot : constraintQuotientWithFactor S (principalConstraintFactor S (V₀ e₀)) (V e₀) (V₀ e₀) c' = m₁⁻¹ * (V e₀ c' * m₂ * (V e₀ c')⁻¹) * (V e₀ c' * (V₀ e₀ c')⁻¹) := by
      rw [hm₁, hm₂]
      unfold constraintQuotientWithFactor
      group
    have h₁ := Units.norm_inv_sub_one_le_two_mul _ hn₁ (by linarith only [hDK, hδA])
    have h₂ : ‖((V e₀ c' * m₂ * (V e₀ c')⁻¹ : GLN) : Mat) - 1‖ ≤ 32 * (K * D) := by
      have h₃ : ((V e₀ c' * m₂ * (V e₀ c')⁻¹ : GLN) : Mat) - 1 = (V e₀ c' : Mat) * ((m₂ : Mat) - 1) * ((V e₀ c')⁻¹ : GLN).val := by
        rw [mul_sub, sub_mul, mul_one, Units.mul_inv, Units.val_mul, Units.val_mul]
      rw [h₃]
      calc ‖(V e₀ c' : Mat) * ((m₂ : Mat) - 1) * ((V e₀ c')⁻¹ : GLN).val‖ ≤ ‖(V e₀ c' : Mat)‖ * ‖(m₂ : Mat) - 1‖ * ‖((V e₀ c')⁻¹ : GLN).val‖ :=
            (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
        _ = ‖(V e₀ c' : Mat)‖ * ‖((V e₀ c')⁻¹ : GLN).val‖ * ‖(m₂ : Mat) - 1‖ := by ring
        _ ≤ K * (32 * D) := mul_le_mul hVK hn₂ (norm_nonneg _) hK₀.le
        _ = 32 * (K * D) := by ring
    have hη' : ‖((V e₀ c' * (V₀ e₀ c')⁻¹ : GLN) : Mat) - 1‖ ≤ 1 / 16 := by
      refine hη.trans (one_div_le_one_div_of_le (by norm_num) ?_)
      have h₃ : 1 ≤ A * K := one_le_mul_of_one_le_of_one_le (by linarith only [hA₁]) hK
      linarith only [h₃]
    have hval : ((m₁⁻¹ * (V e₀ c' * m₂ * (V e₀ c')⁻¹) * (V e₀ c' * (V₀ e₀ c')⁻¹) : GLN) : Mat) = ((m₁⁻¹ : GLN) : Mat) * ((V e₀ c' * m₂ * (V e₀ c')⁻¹ : GLN) : Mat) * ((V e₀ c' * (V₀ e₀ c')⁻¹ : GLN) : Mat) :=
      (Units.val_mul _ _).trans (congrArg (· * ((V e₀ c' * (V₀ e₀ c')⁻¹ : GLN) : Mat)) (Units.val_mul _ _))
    rw [hquot, hval]
    have h₄ := one_add_norm_mul_sub_one ((m₁⁻¹ : GLN) : Mat) ((V e₀ c' * m₂ * (V e₀ c')⁻¹ : GLN) : Mat)
    have h₅ := one_add_norm_mul_sub_one (((m₁⁻¹ : GLN) : Mat) * ((V e₀ c' * m₂ * (V e₀ c')⁻¹ : GLN) : Mat)) ((V e₀ c' * (V₀ e₀ c')⁻¹ : GLN) : Mat)
    have h₆ : ‖((m₁⁻¹ : GLN) : Mat) - 1‖ ≤ 1 / 16 := by linarith only [h₁, hDK, hδA]
    have h₇ : ‖((V e₀ c' * m₂ * (V e₀ c')⁻¹ : GLN) : Mat) - 1‖ ≤ 1 / 16 := by linarith only [h₂, hδA]
    have h₈ := mul_le_mul (add_le_add_right h₆ 1) (add_le_add_right h₇ 1) (by positivity) (by positivity)
    have h₉ := mul_le_mul (h₄.trans h₈) (add_le_add_right hη' 1) (by positivity) (by norm_num)
    have h₁₀ : (1 + 1 / 16 : ℝ) * (1 + 1 / 16) * (1 + 1 / 16) < 2 := by norm_num
    linarith only [h₅, h₉, h₁₀]
  have hlog : AnalyticAt ℂ (fun e ↦ (Complex.I * (c'.ac : ℂ))⁻¹ • LogM (constraintQuotientWithFactor S (principalConstraintFactor S (V₀ e)) (V e) (V₀ e) c' : Mat)) e₀ :=
    ((analyticOnNhd_LogM _ hq₁).comp_of_eq hq rfl).fun_const_smul
  refine hlog.congr ?_
  filter_upwards [(hq.continuousAt.sub continuousAt_const).norm.eventually_lt_const hq₁] with e he
  exact congrArg ((Complex.I * (c'.ac : ℂ))⁻¹ • ·) (Logarithm.principalLog_eq_LogM he).symm

end RetainedGauge

end CoreLean

end
