module

public import CoreLean.UnitLocalFieldProof
public import CoreLean.WilsonLoop.Core.BoundaryTransport

/-!
# The average of a moved configuration at a bond

`prop:relative-average-order`(i)–(iv) (Core, `BALABAN_CORE.tex`) at one bond `b = (μ, y)` of `T^{(n)}`, over the complex base
`𝐔 = e^{iA}U₀`, in the form in which the proof of `lem:boundary-transport` uses it: with `m = Mⁿ(𝐔)(b)` and
`m' = Mⁿ(e^{iH}𝐔)(b)`,

* `‖m'm⁻¹ - 1‖ ≤ C t`, where `t` bounds `Lⁿ‖H‖` on the two blocks `Bⁿ(b_±)`, and
* `‖Ad_m X‖ ≤ 2‖X‖`.

The levels of the pair (`admissiblePair_order_levels`) give `m' = v₋e^{iB}m v₊⁻¹` with `‖B‖ ≤ 2t` and `v_± = e^{iZ_±}`,
`‖Z_±‖ ≤ C₂t`. The forms `A` and `H` contain the spacing `a₀`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator
open NormedSpace

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages MultiscaleAverages LatticePaths RelativeAverage RegularAverages
  AxialStraightLattice RetainedGauge RetainedUnit AverageHolo

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- `‖e^{±iX}‖ ≤ 5/4` for `‖X‖ ≤ 1/8`. -/
theorem norm_expU_le_of_le [NeZero N] {X : Mat} (hX : ‖X‖ ≤ 1 / 8) :
    ‖((expU X : GLN) : Mat)‖ ≤ 5 / 4 ∧ ‖(((expU X)⁻¹ : GLN) : Mat)‖ ≤ 5 / 4 := by
  have key : ∀ Y : Mat, ‖Y‖ ≤ 1 / 8 → ‖((expU Y : GLN) : Mat)‖ ≤ 5 / 4 := fun Y hY => by
    have h := RetainedSmallField.norm_exp_sub_one_le_two (x := Y) (hY.trans (by norm_num))
    calc ‖((expU Y : GLN) : Mat)‖ = ‖(exp Y - 1) + 1‖ := by rw [sub_add_cancel]; rfl
      _ ≤ ‖exp Y - 1‖ + ‖(1 : Mat)‖ := norm_add_le _ _
      _ ≤ 5 / 4 := by rw [norm_one]; linarith only [h, hY]
  refine ⟨key X hX, ?_⟩
  rw [show ((expU X)⁻¹ : GLN) = expU (-X) from Units.ext (by rw [expU_inv_val, expU_val])]
  exact key (-X) (by rwa [norm_neg])

/-- `‖Ad_{e^{iX}V}Y‖ ≤ 2‖Y‖` and `‖Ad⁻¹_{e^{iX}V}Y‖ ≤ 2‖Y‖` for a unitary `V` and `‖X‖ ≤ 1/8`. -/
theorem norm_Ad_expU_mul_le [NeZero N] {X : Mat} {V : GLN} (hX : ‖X‖ ≤ 1 / 8)
    (hV : (V : Mat) ∈ Matrix.unitaryGroup (Fin N) ℂ) (Y : Mat) :
    ‖Ad (expU (Complex.I • X) * V) Y‖ ≤ 2 * ‖Y‖ := by
  obtain ⟨h1, h2⟩ := norm_expU_le_of_le (X := Complex.I • X) (by rwa [norm_I_smul'])
  have e : Ad (expU (Complex.I • X) * V) Y =
      ((expU (Complex.I • X) : GLN) : Mat) * Ad V Y * (((expU (Complex.I • X))⁻¹ : GLN) : Mat) := by
    rw [Ad_mul]; rfl
  have h3 : ‖Ad V Y‖ ≤ ‖Y‖ := (SupportCont.opNorm_Ad_unitary hV Y).le
  rw [e]
  calc _ ≤ 5 / 4 * ‖Y‖ * (5 / 4) :=
        (norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul h1 h3 (norm_nonneg _) (by norm_num))) h2
          (norm_nonneg _) (by positivity))
    _ ≤ 2 * ‖Y‖ := by linarith only [norm_nonneg Y]

/-- **The levels of a pair at a bond** (`admissiblePair_order_levels`), from the plaquettes of `U₀` and the sizes of the forms on
a set `Q` which contains the two blocks of the bond. -/
theorem exists_pair_levels [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ δ C₂ : ℝ, 0 < δ ∧ 0 ≤ C₂ ∧ ∀ (S : SeqDom), hS S = h → ∀ (n : ℕ), n ≤ S.k →
      ∀ (Q : Set (Site (SequenceAverages.N0 S))) (U₀ : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G U₀ →
      ∀ (A H : Form1 N (SequenceAverages.N0 S)) (α t' t : ℝ), 0 ≤ α → α ≤ δ → 0 ≤ t' → t' ≤ δ → 0 ≤ t → t ≤ δ →
      (∀ μ ν x, x ∈ Q → x + unit _ μ ∈ Q → x + unit _ ν ∈ Q → x + unit _ μ + unit _ ν ∈ Q →
        hs (((plaq U₀ μ ν x : GLN) : Mat) - 1) ≤ α * (((S.L : ℝ) ^ 2)⁻¹) ^ n) →
      (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → (S.L : ℝ) ^ n * ‖A μ x‖ ≤ t') →
      (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → (S.L : ℝ) ^ n * ‖H μ x‖ ≤ t) →
      ∀ (μ : Fin 4) (y : Site (nn (hS S) S.mT S.k n)), blockN S n y ⊆ Q → blockN S n (y + unit _ μ) ⊆ Q →
        RetainedAdmissiblePair.AdmissiblePairOrderLevels G S U₀ A H n μ (cOf (hS S) S.mT S.k y) α t' t C₂ := by
  obtain ⟨δ, C₂, hδ, hC₂, hOrd⟩ := RetainedAdmissiblePair.admissiblePair_order_levels G hGc h hh
  refine ⟨δ, C₂, hδ, hC₂, ?_⟩
  intro S hSh n hn Q U₀ hU₀ A H α t' t hα hαc ht' ht'c ht htc hP hA hH μ y hy hy'
  have hLr : (((2 * hS S + 1 : ℕ) : ℝ)) = (S.L : ℝ) := by rw [← L_eq S]
  have hLpos : (0 : ℝ) < (S.L : ℝ) ^ n := pow_pos (by exact_mod_cast S.Lpos) n
  have hQ : ∀ x, Rg (hS S) n μ 0 x →
      img (hS S) (LevelsBridge.baseOf (hS S) S.mT S.k (cOf (hS S) S.mT S.k y) n 0) 0 x ∈ Q :=
    fun x hx => img_mem_of_blocks S hn hy hy' hx
  have hform : ∀ (E : Form1 N (SequenceAverages.N0 S)) (s : ℝ),
      (∀ ρ x, x ∈ Q → x + unit _ ρ ∈ Q → (S.L : ℝ) ^ n * ‖E ρ x‖ ≤ s) → ∀ ρ x, RB (hS S) n μ 0 x ρ →
      ‖E ρ (img (hS S) (LevelsBridge.baseOf (hS S) S.mT S.k (cOf (hS S) S.mT S.k y) n 0) 0 x)‖ ≤
        s * ((((2 * hS S + 1 : ℕ) : ℝ)) ^ n)⁻¹ := fun E s hE ρ x hx => by
    have hb := hE ρ _ (hQ x hx.2.1) (by rw [← img_add_single]; exact hQ _ hx.2.2)
    rw [hLr, ← div_eq_mul_inv, le_div_iff₀ hLpos, mul_comm]
    exact hb
  exact hOrd S hSh U₀ hU₀ n hn μ (cOf (hS S) S.mT S.k y) α t' t
    (fun l hl => four_h_le_nn S (lt_of_lt_of_le hl hn)) hα hαc ht'
    ht'c ht htc
    (fun μ' ν' x _ h0 h1 h2 h3 => by
      have e1 := img_add_single' S y x μ'
      have e2 := img_add_single' S y x ν'
      have e3 : img (hS S) (LevelsBridge.baseOf (hS S) S.mT S.k (cOf (hS S) S.mT S.k y) n 0) 0
          (x + Pi.single μ' 1 + Pi.single ν' 1) =
          img (hS S) (LevelsBridge.baseOf (hS S) S.mT S.k (cOf (hS S) S.mT S.k y) n 0) 0 x +
            unit _ μ' + unit _ ν' := by
        rw [img_add_single', img_add_single']
      have hp := hP μ' ν' _ (hQ x h0) (e1 ▸ hQ _ h1) (e2 ▸ hQ _ h2) (e3 ▸ hQ _ h3)
      rw [hLr]
      exact hp)
    A H (hform A t' hA) (hform H t hH)

/-- **The logarithm conditions of the averages of `e^{iA}U₀` at a bond** (`qgood1_of_levels` over the levels of the pair). -/
theorem exists_qgood_move [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c : ℝ, 0 < c ∧ ∀ (S : SeqDom), hS S = h → ∀ (n : ℕ), n ≤ S.k →
      ∀ (Q : Set (Site (SequenceAverages.N0 S))) (U₀ : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G U₀ →
      ∀ (A : Form1 N (SequenceAverages.N0 S)) (α t' : ℝ), 0 ≤ α → α ≤ c → 0 ≤ t' → t' ≤ c →
      (∀ μ ν x, x ∈ Q → x + unit _ μ ∈ Q → x + unit _ ν ∈ Q → x + unit _ μ + unit _ ν ∈ Q →
        hs (((plaq U₀ μ ν x : GLN) : Mat) - 1) ≤ α * (((S.L : ℝ) ^ 2)⁻¹) ^ n) →
      (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → (S.L : ℝ) ^ n * ‖A μ x‖ ≤ t') →
      ∀ (μ : Fin 4) (y : Site (nn (hS S) S.mT S.k n)), blockN S n y ⊆ Q → blockN S n (y + unit _ μ) ⊆ Q →
        SFCov.QGood1 (hS S) S.mT S.k (moveC U₀ A) n μ y := by
  obtain ⟨δ, C₂, hδ, hC₂, hOrd⟩ := exists_pair_levels G hGc h hh
  obtain ⟨cq, hcq, hQG⟩ := qgood1_of_levels (N := N) h
  set K : ℝ := 4 * (2 * C₂ + 5) with hK
  have hK0 : 0 < K := by positivity
  refine ⟨min δ (min (cq / 2) (cq / K)), lt_min hδ (lt_min (by positivity) (by positivity)), ?_⟩
  intro S hSh n hn Q U₀ hU₀ A α t' hα hαc ht' ht'c hP hA μ y hy hy'
  have s1 := hαc.trans (min_le_left _ _)
  have s2 := ht'c.trans (min_le_left _ _)
  have s3 := hαc.trans ((min_le_right _ _).trans (min_le_left _ _))
  have s4 := ht'c.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hO := hOrd S hSh n hn Q U₀ hU₀ A 0 α t' 0 hα s1 ht' s2 le_rfl hδ.le hP hA (fun _ _ _ _ => by simp) μ y hy hy'
  subst hSh
  have hL1 : (1 : ℝ) ≤ (((2 * hS S + 1 : ℕ) : ℝ)) := by exact_mod_cast (by omega : 1 ≤ 2 * hS S + 1)
  have hinv : ∀ j : ℕ, ((((2 * hS S + 1 : ℕ) : ℝ)) ^ j)⁻¹ ≤ 1 := fun j => inv_le_one_of_one_le₀ (one_le_pow₀ hL1)
  have hinv2 : ∀ j : ℕ, (((((2 * hS S + 1 : ℕ) : ℝ)) ^ 2)⁻¹) ^ j ≤ 1 := fun j =>
    pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (one_le_pow₀ hL1))
  have ht'K : K * t' ≤ cq := by have := (le_div_iff₀ hK0).1 s4; linarith only [this]
  have hq := hQG S.mT S.k (fun l hl => four_h_le_nn S hl) n hn μ (cOf (hS S) S.mT S.k y) (moveC U₀ A)
    (SFBounds.VBchain (hS S) S.mT S.k G U₀) (RetainedAdmissiblePair.rawBaseLevelForm S G U₀ A)
    (2 * α) (K * t') (fun l => (SFBounds.VBchain_mem _ _ _ G hGc U₀ hU₀ l).gauge) (by positivity)
    (by positivity) (by linarith only [s3]) ht'K
    (fun l hl ρ x hx μ' ν' z hz => (hO.1.2.1 l hl ρ x hx μ' ν' z hz).trans
      (by have := mul_le_of_le_one_right hα (hinv2 (n - l)); linarith only [this]))
    (fun l hl ρ x hx => by
      obtain ⟨he, hb, -, -⟩ := hO.2.2.1 l hl ρ x hx
      exact ⟨he, hb.trans (mul_le_of_le_one_right (by positivity) (hinv (n - l)))⟩)
  rwa [baseOf_top] at hq

/-- **The average of a moved configuration at a bond** (`prop:relative-average-order`(i)–(iv)). -/
theorem exists_averaged_move [NeZero N] (G : GaugeGroup N) (hGc : IsClosed G.mats) (h : ℕ) (hh : 1 ≤ h) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (S : SeqDom), hS S = h → ∀ (n : ℕ), n ≤ S.k →
      ∀ (Q : Set (Site (SequenceAverages.N0 S))) (U₀ : Config N (SequenceAverages.N0 S)), LatticeKappa.IsGField G U₀ →
      ∀ (A H : Form1 N (SequenceAverages.N0 S)) (α t' t : ℝ), 0 ≤ α → α ≤ c → 0 ≤ t' → t' ≤ c → 0 ≤ t → t ≤ c →
      (∀ μ ν x, x ∈ Q → x + unit _ μ ∈ Q → x + unit _ ν ∈ Q → x + unit _ μ + unit _ ν ∈ Q →
        hs (((plaq U₀ μ ν x : GLN) : Mat) - 1) ≤ α * (((S.L : ℝ) ^ 2)⁻¹) ^ n) →
      (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → (S.L : ℝ) ^ n * ‖A μ x‖ ≤ t') →
      (∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → (S.L : ℝ) ^ n * ‖H μ x‖ ≤ t) →
      ∀ (μ : Fin 4) (y : Site (nn (hS S) S.mT S.k n)), blockN S n y ⊆ Q → blockN S n (y + unit _ μ) ⊆ Q →
        ‖((averaged S (moveC (moveC U₀ A) H) n μ y * (averaged S (moveC U₀ A) n μ y)⁻¹ : GLN) : Mat) - 1‖ ≤ C * t ∧
        ∀ Y : Mat, ‖Ad (averaged S (moveC U₀ A) n μ y) Y‖ ≤ 2 * ‖Y‖ := by
  obtain ⟨δ, C₂, hδ, hC₂, hOrd⟩ := exists_pair_levels G hGc h hh
  have hK : 0 < 128 * (C₂ + 5) := by positivity
  refine ⟨min δ (1 / (128 * (C₂ + 5))), 16 * (C₂ + 1), lt_min hδ (by positivity), by positivity, ?_⟩
  intro S hSh n hn Q U₀ hU₀ A H α t' t hα hαc ht' ht'c ht htc hP hA hH μ y hy hy'
  have small : ∀ s : ℝ, s ≤ min δ (1 / (128 * (C₂ + 5))) → 128 * ((C₂ + 5) * s) ≤ 1 := fun s hs => by
    have := (le_div_iff₀ hK).1 (hs.trans (min_le_right _ _))
    linarith only [this]
  have hO := hOrd S hSh n hn Q U₀ hU₀ A H α t' t hα (hαc.trans (min_le_left _ _)) ht' (ht'c.trans (min_le_left _ _)) ht
    (htc.trans (min_le_left _ _)) hP hA hH μ y hy hy'
  have hrb := rb_top (hS S) n μ
  obtain ⟨hD, hDn, hF, hB⟩ := hO.2.2.1 n le_rfl μ 0 hrb
  obtain ⟨Z, hZ, hZn⟩ := hO.2.2.2 n le_rfl 0 hrb.1 hrb.2.1
  obtain ⟨Z', hZ', hZn'⟩ := hO.2.2.2 n le_rfl _
    (lat_add_smul hrb.1 _) hrb.2.2
  rw [← img_unit (LevelsBridge.baseOf (hS S) S.mT S.k (cOf (hS S) S.mT S.k y) n n) hrb.1 μ] at hZ'
  simp only [img_zero', baseOf_top, Nat.sub_self, pow_zero, _root_.inv_one, mul_one] at hD hDn hF hB hZ hZn hZ' hZn'
  have hs := small t htc
  have hs' := small t' ht'c
  have hC₂t : 0 ≤ C₂ * t := mul_nonneg hC₂ ht
  have hC₂t' : 0 ≤ C₂ * t' := mul_nonneg hC₂ ht'
  have hAd : ∀ Y : Mat, ‖Ad (averaged S (moveC U₀ A) n μ y) Y‖ ≤ 2 * ‖Y‖ := fun Y => by
    rw [hD]
    exact norm_Ad_expU_mul_le (hDn.trans (by linarith only [hs', hC₂t', ht']))
      (G.unitary _ (SFBounds.VBchain_mem _ _ _ G hGc U₀ hU₀ n μ y)) Y
  refine ⟨?_, hAd⟩
  set m := averaged S (moveC U₀ A) n μ y with hm
  set B := SFBounds.BchainV (hS S) S.mT S.k (averaged S (moveC U₀ A)) H n μ y with hBdef
  have hav : averaged S (moveC (moveC U₀ A) H) n μ y =
      expU (Complex.I • Z) * (expU (Complex.I • B) * m) * (expU (Complex.I • Z'))⁻¹ := by
    rw [averaged_eq_gauge_factorData S .mean (moveC U₀ A) (moveC (moveC U₀ A) H) n hn, ← hZ, ← hZ']
    change _ * _ * _ = _
    rw [hF]
    rfl
  have e : ((averaged S (moveC (moveC U₀ A) H) n μ y * m⁻¹ : GLN) : Mat) =
      ((expU (Complex.I • Z) : GLN) : Mat) * ((expU (Complex.I • B) : GLN) : Mat) * 1 *
        ((m * (expU (Complex.I • Z'))⁻¹ * m⁻¹ : GLN) : Mat) := by
    rw [hav, mul_one, ← Units.val_mul, ← Units.val_mul]
    congr 1
    group
  have hexp : ∀ (X : Mat) (s : ℝ), ‖X‖ ≤ s → s ≤ 1 → ‖((expU (Complex.I • X) : GLN) : Mat) - 1‖ ≤ 2 * s := by
    intro X s hX hs1
    have h1 := RetainedSmallField.norm_exp_sub_one_le_two (x := Complex.I • X)
      (by rw [norm_I_smul']; exact hX.trans hs1)
    rw [norm_I_smul'] at h1
    exact h1.trans (by linarith only [hX])
  have h1 := hexp Z _ hZn (by linarith only [hs, hC₂t, ht])
  have h2 := hexp B _ hB (by linarith only [hs, hC₂t, ht])
  have h3 : ‖((m * (expU (Complex.I • Z'))⁻¹ * m⁻¹ : GLN) : Mat) - 1‖ ≤ 4 * (C₂ * t) := by
    have e3 : ((m * (expU (Complex.I • Z'))⁻¹ * m⁻¹ : GLN) : Mat) - 1 =
        Ad m ((((expU (Complex.I • Z'))⁻¹ : GLN) : Mat) - 1) := by
      rw [← Ad_sub_one]; rfl
    have h4 := hexp (-Z') _ ((norm_neg Z').le.trans hZn') (by linarith only [hs, hC₂t, ht])
    have e4 : ((expU (Complex.I • Z'))⁻¹ : GLN) = expU (Complex.I • -Z') :=
      Units.ext (by rw [expU_inv_val, expU_val, smul_neg])
    rw [e3, e4]
    exact (hAd _).trans (by linarith only [h4])
  have h5 := norm_prod_sub_exp_le (ρ := 4 * ((C₂ + 1) * t)) (E := (1 : Mat)) (by linarith only [hs, hC₂t, ht])
    (h1.trans (by linarith only [hC₂t, ht])) (h2.trans (by linarith only [hC₂t, ht]))
    (h3.trans (by linarith only [ht])) (by rw [norm_one]; norm_num) norm_one.le
  rw [e]
  exact h5.trans (by linarith only)

end CoreLean.WilsonLoop

end
