module

public import CoreLean.WilsonLoop.Core.ChainExcess
public import CoreLean.WilsonLoop.Core.ExplicitConditionsBridge
public import CoreLean.WilsonLoop.Core.ExplicitExcess

/-!
# The explicit conditions for the third configuration

Core, `prop:membership-chain`, the sites (a): outside the inner region the third configuration is, up to a gauge transformation, the move `e^{ia₀𝔡}𝐔` of the argument, with the excess of `prop:chain-excess`
(`DomainSeq.IsExcessOn`).  If the argument with the current of its base satisfies the explicit conditions for the scale `n`, and the excess has the room `eq:excess-hypothesis`, then `e^{ia₀𝔡}𝐔` with its current
satisfies the explicit conditions for the scale `j ≤ n` on the domain of a term, with the radii `θρ` if `j < n` and `ρ⁺` if `j = n`.

## Main statements

* `ExplicitConditions.of_isExcessOn`.

## References

* Core `prop:membership-chain`, `eq:excess-hypothesis`, `prop:chain-excess`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators RetainedSmallField Transports LatticePaths LatticeKappa Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {C : CubeSystem} {e : ℕ} {he : e ≤ C.mT} {R : ℕ} {D : DomainSeq C.toScales e he R} {hD₀ : C.eM ≤ C.mT} {R₀ : ℕ} [NeZero R₀]

/-- The room for the three excesses from the room for one of them. -/
private theorem room_of_mul_le {CJ Cα t c R₀ R₁ : ℝ} (hCJ : 1 ≤ CJ) (hCα : 1 ≤ Cα) (ht : 0 ≤ t) (hc : 0 ≤ c) (hR : R₀ ≤ Cα * R₁) (h : 20 * CJ * Cα * t ≤ c * R₀) :
    20 * t ≤ c * R₀ ∧ 2 * t ≤ c * R₁ ∧ t ≤ c * (R₀ / CJ) := by
  have hCJ₀ : 0 < CJ := one_pos.trans_le hCJ
  have hCα₀ : 0 < Cα := one_pos.trans_le hCα
  have h₁ : 20 * t ≤ 20 * CJ * Cα * t := by
    have := mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hCJ hCα) (by positivity : 0 ≤ 20 * t)
    linarith only [this]
  refine ⟨h₁.trans h, ?_, ?_⟩
  · have h₂ : Cα * (20 * CJ * t) ≤ Cα * (c * R₁) := by
      have := mul_le_mul_of_nonneg_left hR hc
      linarith only [this, h]
    have h₃ := le_of_mul_le_mul_left h₂ hCα₀
    have h₄ := mul_le_mul_of_nonneg_right hCJ (by positivity : 0 ≤ 20 * t)
    linarith only [h₃, h₄, ht]
  · rw [← mul_div_assoc, le_div_iff₀ hCJ₀]
    have h₂ := mul_le_mul_of_nonneg_right hCα (by positivity : 0 ≤ 20 * (t * CJ))
    have h₃ : 0 ≤ t * CJ := by positivity
    linarith only [h, h₂, h₃]

/-- **The explicit conditions of a pair with an excess, with general factors** (Core `prop:membership-chain`, the sites (a)).  The hypotheses are those of `ExplicitConditions.of_isExcessOn`, with factors `d_i` for the scale `j` such that a bound with the factor `θc_{n,m}` in the unit `a_m`, formed with the unit
`a_i`, together with an excess with the room `eq:excess-hypothesis`, is a bound with the factor `d_i`. -/
theorem ExplicitConditions.of_isExcessOn_factor (D₀ : DomainSeq C.toScales C.eM hD₀ R₀) (hG : G.LieInput) {β βd θ CJ Cα : ℝ} {ρ₀ ρ₁ d : ℕ → ℝ} {n j : ℕ} {Ω : ℕ → Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))}
    {Y : Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))} {Ub U W₀ : Config N C.size} {J₀ A' 𝔡 : Form1 N C.size} {K : Form2 N (SequenceAverages.N0 D₀.toSeqDom)} {ψ : Form0 N (SequenceAverages.N0 D₀.toSeqDom)}
    {p : Form1 N (SequenceAverages.N0 D₀.toSeqDom)} (hL : 28 ≤ C.L) (hN : 4 < C.size) (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hβ₀ : 0 ≤ β) (hβ : β ≤ 1 / 4) (hβd : 0 ≤ βd) (hCJ : 1 ≤ CJ) (hCα : 1 ≤ Cα) (hρ₀ : ∀ i, 0 ≤ ρ₀ i)
    (hρ₁ : ∀ i, 0 ≤ ρ₁ i) (hgr₀ : RadiusGrowth ρ₀) (hgr₁ : RadiusGrowth ρ₁) (hα : ∀ i, ρ₀ i ≤ Cα * ρ₁ i) (hsm₀ : ∀ i, √N * ρ₀ i ≤ 1 / 512) (hsm₁ : ∀ i, ρ₁ i ≤ 1 / 1024)
    (h : ExplicitConditions D₀.toSeqDom G βd Ω n Y (fun m ↦ θ * layerFactor β n m) ρ₀ ρ₁ CJ (Ub.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 J₀) (U.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 A') K ψ p)
    (hΩ : Ω 0 = Set.univ) {X : Finset (Site C.size)} (hXY : C.toTorus X ⊆ Y) {ρ : Site C.size → ℝ} {F : SecondEntryForms N C.size} (hF : D.IsExcessOn hG X βd U Ub W₀ ρ 𝔡 F)
    (hJ₀ : ∀ b ∈ innerBondsIn X, J₀ b.1 b.2 = current (C.spacing 0 : ℂ) hG W₀ b.1 b.2) (hρs : ∀ x ∈ X, ρ x ≤ 1 / 1024) {Ω' : ℕ → Finset (Site C.size)} (hd : ∀ {r : ℕ → ℝ}, (∀ i, 0 ≤ r i) → RadiusGrowth r → ∀ {i m : ℕ}, i ≤ j → i ≤ m →
      (∃ x ∈ X, x ∈ layerOf Ω' j X i ∧ InLayer D₀.toSeqDom Ω n m (x.cast D₀.size_eq_N0)) → ∀ {t : ℝ}, (i = m → t ≤ min (β * θ / 2) ((1 - θ) * (1 - β)) * 2⁻¹ ^ (n - m) * r m) → (i < m → t ≤ min (β * θ / 2) ((1 - θ) * (1 - β)) * r i) →
      sp D₀.toSeqDom.L D₀.toSeqDom.k i / sp D₀.toSeqDom.L D₀.toSeqDom.k m * (θ * layerFactor β n m * r m) + t ≤ d i * r i)
    (hlay : ∀ x ∈ X, ∀ i ≤ j, x ∈ layerOf Ω' j X i → ∀ m, InLayer D₀.toSeqDom Ω n m (x.cast D₀.size_eq_N0) → i ≤ D.toDomSeq.sc x ∧ D.toDomSeq.sc x ≤ m ∧
      (i = m → 20 * CJ * Cα * ρ x ≤ min (β * θ / 2) ((1 - θ) * (1 - β)) * 2⁻¹ ^ (n - m) * ρ₀ m) ∧ (i < m → 20 * CJ * Cα * (C.spacing i / D.spacingAt x * ρ x) ≤ min (β * θ / 2) ((1 - θ) * (1 - β)) * ρ₀ i))
    {V : Config N C.size} {J' : Form1 N C.size} (hV : ∀ μ x, V μ x ∈ G.complexified) (hVX : EqOnBondsIn X V (expMul (C.spacing 0 : ℂ) 𝔡 Ub))
    (hJ' : ∀ b ∈ innerBondsIn X, J' b.1 b.2 = current (C.spacing 0 : ℂ) hG (expMul (C.spacing 0 : ℂ) 𝔡 Ub) b.1 b.2) :
    ExplicitConditions D₀.toSeqDom G βd (fun l ↦ C.toTorus (Ω' l)) j (C.toTorus X) d ρ₀ ρ₁ CJ (V.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 J')
      (U.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 (movedForm (C.spacing 0) 𝔡 A')) (K + (F.cast D₀.size_eq_N0).K) ψ (p + (F.cast D₀.size_eq_N0).p) := by
  have hX := D₀.ef_preimage_toTorus X
  have h₀ := C.spacing_pos 0
  have hUG : IsGField G U := fun μ x ↦ by
    have := h.real_mem μ (x.cast D₀.size_eq_N0)
    rwa [Config.cast_apply_cast] at this
  -- a site of `X` and its layers
  have hlayer {i : ℕ} {x : Site C.size} (hx : x ∈ X) (hy : InLayer D₀.toSeqDom (fun l ↦ C.toTorus (Ω' l)) j i (x.cast D₀.size_eq_N0)) : i ≤ j ∧ x ∈ layerOf Ω' j X i := (D₀.inLayer_toTorus_iff hx).1 hy
  have hexm (y : Site (SequenceAverages.N0 D₀.toSeqDom)) : ∃ m, InLayer D₀.toSeqDom Ω n m y := (exists_inLayer hΩ n y).imp fun _ h ↦ h.1
  have hfin : fineSet D₀.toSeqDom (C.toTorus X) ⊆ fineSet D₀.toSeqDom Y := fun x hx ↦ hXY hx
  have hρ {x : Site C.size} (hx : x ∈ X) : 0 ≤ ρ x := (unitNorm_nonneg (D.spacingAt_pos x).le).trans (hF.unitNorm_le x hx)
  have hfac (m : ℕ) : 0 ≤ θ * layerFactor β n m ∧ θ * layerFactor β n m ≤ 1 := by
    have h₁ := layerFactor_le_one hβ₀ n m
    have h₂ : 0 ≤ layerFactor β n m := by
      have : 0 ≤ β * 2⁻¹ ^ (n - m) := by positivity
      simp only [layerFactor]
      linarith only [this, hβ]
    exact ⟨mul_nonneg hθ h₂, mul_le_one₀ hθ₁ h₂ h₁⟩
  -- the form `A'` of the argument at the bonds of `X`, in the unit of the layer and in the smallest unit
  have hbY {μ : Fin 4} {x : Site C.size} (hb : (μ, x) ∈ bondsIn X) : x.cast D₀.size_eq_N0 ∈ bondsOf (fineSet D₀.toSeqDom Y) μ :=
    have h₁ := (cast_mem_bondsOf_fineSet_iff hX).2 hb
    ⟨hfin h₁.1, hfin h₁.2⟩
  have hA {μ : Fin 4} {x : Site C.size} (hb : (μ, x) ∈ bondsIn X) {m : ℕ} (hm : InLayer D₀.toSeqDom Ω n m (x.cast D₀.size_eq_N0)) : C.spacing m * ‖A' μ x‖ ≤ 1 / 1024 := by
    have h₁ := h.form_sup m _ hm μ (hbY hb)
    rw [Form1.cast_apply_cast, D₀.sp_toSeqDom] at h₁
    exact h₁.trans ((mul_le_of_le_one_left (hρ₁ m) (hfac m).2).trans (hsm₁ m))
  have hA₀ {μ : Fin 4} {x : Site C.size} (hb : (μ, x) ∈ bondsIn X) : C.spacing 0 * ‖A' μ x‖ ≤ 1 / 1024 := by
    obtain ⟨m, hm⟩ := hexm (x.cast D₀.size_eq_N0)
    exact (mul_le_mul_of_nonneg_right (C.spacing_monotone (Nat.zero_le m)) (norm_nonneg _)).trans (hA hb hm)
  have ha (x : Site C.size) : C.spacing 0 ≤ D.spacingAt x := C.spacing_monotone (Nat.zero_le _)
  have h𝔡 {x : Site C.size} (hx : x ∈ X) (μ : Fin 4) : C.spacing 0 * ‖𝔡 μ x‖ ≤ 1 / 1024 :=
    (mul_le_mul_of_nonneg_right (ha x) (norm_nonneg _)).trans ((mul_norm_le_unitNorm (U := U) (D.spacingAt_pos x).le μ).trans ((hF.unitNorm_le x hx).trans (hρs x hx)))
  -- `𝐔 = e^{ia₀A'}U`, and the form of the move
  have hUb {μ : Fin 4} {x : Site C.size} (hb : (μ, x) ∈ bondsIn X) : Ub μ x = expMul (C.spacing 0 : ℂ) A' U μ x := by
    have h₁ := h.rep μ _ (hbY hb)
    rwa [Config.cast_apply_cast, Config.cast_apply_cast, Form1.cast_apply_cast, D₀.aC_toSeqDom] at h₁
  -- a quantity in the unit `a(x)`, formed with the unit `a_i`
  have hunit {i k : ℕ} {x : Site C.size} (hi : i ≤ D.toDomSeq.sc x) (hk : k ≠ 0) {t c : ℝ} (ht : 0 ≤ t) (hc : D.spacingAt x ^ k * t ≤ c) : C.spacing i ^ k * t ≤ C.spacing i / D.spacingAt x * c := by
    have h₁ := sp_pow_mul_le_of_le (S := D₀.toSeqDom) hi hk ht (c := c) (by rw [D₀.sp_toSeqDom]; exact hc)
    rwa [D₀.sp_toSeqDom, D₀.sp_toSeqDom] at h₁
  -- the excess in the unit `a_i`
  obtain ⟨ε, hε⟩ : ∃ ε : ℕ → Site (SequenceAverages.N0 D₀.toSeqDom) → ℝ, ∀ i y, ε i y = C.spacing i / D.spacingAt (y.cast D₀.size_eq_N0.symm) * max (ρ (y.cast D₀.size_eq_N0.symm)) 0 := ⟨_, fun _ _ ↦ rfl⟩
  have hε₀ (i : ℕ) (y : Site (SequenceAverages.N0 D₀.toSeqDom)) : 0 ≤ ε i y := by
    rw [hε]
    exact mul_nonneg (div_pos (C.spacing_pos i) (D.spacingAt_pos _)).le (le_max_right _ _)
  have hεX {i : ℕ} {x : Site C.size} (hx : x ∈ X) : ε i (x.cast D₀.size_eq_N0) = C.spacing i / D.spacingAt x * ρ x := by rw [hε, Site.cast_cast_symm, max_eq_left (hρ hx)]
  have hκ : 0 ≤ min (β * θ / 2) ((1 - θ) * (1 - β)) := le_min (by positivity) (mul_nonneg (by linarith only [hθ₁]) (by linarith only [hβ]))
  have hgrJ : RadiusGrowth fun i ↦ ρ₀ i / CJ := fun i g hig ↦ (div_le_div_of_nonneg_right (hgr₀ i g hig) (zero_le_one.trans hCJ)).trans_eq (mul_div_assoc _ _ _)
  have hsite (y : Site (SequenceAverages.N0 D₀.toSeqDom)) : ∃ x : Site C.size, x.cast D₀.size_eq_N0 = y := Site.cast_surjective _ y
  have hsc {i : ℕ} {x : Site C.size} (hx : x ∈ X) (hy : InLayer D₀.toSeqDom (fun l ↦ C.toTorus (Ω' l)) j i (x.cast D₀.size_eq_N0)) : i ≤ D.toDomSeq.sc x := by
    obtain ⟨m, hm⟩ := hexm (x.cast D₀.size_eq_N0)
    exact (hlay x hx i (hlayer hx hy).1 (hlayer hx hy).2 m hm).1
  have hsize {i : ℕ} {x : Site C.size} (hx : x ∈ X) (hy : InLayer D₀.toSeqDom (fun l ↦ C.toTorus (Ω' l)) j i (x.cast D₀.size_eq_N0)) : F.IsOfSizeOn U X {x} i βd (ε i (x.cast D₀.size_eq_N0)) := by
    have hi := hsc hx hy
    have hq₀ : 0 ≤ C.spacing i / D.spacingAt x := (div_pos (C.spacing_pos i) (D.spacingAt_pos x)).le
    have hq₁ : C.spacing i / D.spacingAt x ≤ 1 := (div_le_one (D.spacingAt_pos x)).2 (C.spacing_monotone hi)
    refine ((hF.size_le x hx).of_scale_le hi (hρ hx) hβd).mono_const ?_
    rw [hεX hx]
    exact mul_le_mul_of_nonneg_right (pow_le_of_le_one hq₀ hq₁ two_ne_zero) (hρ hx)
  have hcorner {x : Site C.size} {μ ν : Fin 4} (hp : plaqCorners x μ ν ⊆ X) : x ∈ X ∧ (μ, x) ∈ bondsIn X ∧ (ν, x) ∈ bondsIn X ∧ (ν, x + unit _ μ) ∈ bondsIn X := by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := plaqCorners_subset_iff.1 hp
    exact ⟨h₁, mem_bondsIn.2 ⟨h₁, h₂⟩, mem_bondsIn.2 ⟨h₁, h₃⟩, mem_bondsIn.2 ⟨h₂, h₄⟩⟩
  refine h.add_excess (E₀ := fun i y ↦ 20 * ε i y) (E₁ := fun i y ↦ 2 * ε i y) (EJ := ε) hG (D₀.size_eq_N0 ▸ hN) hΩ hXY hβd (fun i y ↦ mul_nonneg (by norm_num) (hε₀ i y)) hε₀ (fun m ↦ mul_nonneg (hfac m).1 (hρ₀ m))
    ?_ ?_ (fun μ y ↦ ?_) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · -- the layer factors
    intro i m y hy hm hyX
    obtain ⟨x, rfl⟩ := hsite y
    have hx : x ∈ X := D₀.ef_cast_mem_toTorus_iff.1 hyX
    obtain ⟨hij, hi⟩ := hlayer hx hy
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hlay x hx i hij hi m hm
    have him := h₁.trans h₂
    have hp : 0 ≤ min (β * θ / 2) ((1 - θ) * (1 - β)) * 2⁻¹ ^ (n - m) := mul_nonneg hκ (by positivity)
    have k₁ (e₁ : i = m) := room_of_mul_le hCJ hCα (hε₀ i (x.cast D₀.size_eq_N0)) hp (hα m) (by
      have e₂ : D.toDomSeq.sc x = i := le_antisymm (e₁ ▸ h₂) h₁
      have e₃ : C.spacing i / D.spacingAt x = 1 := by rw [DomainSeq.spacingAt, e₂, div_self (C.spacing_pos i).ne']
      rw [hεX hx, e₃, one_mul]
      exact h₃ e₁)
    have k₂ (e₁ : i < m) := room_of_mul_le hCJ hCα (hε₀ i (x.cast D₀.size_eq_N0)) hκ (hα i) (by rw [hεX hx]; exact h₄ e₁)
    have hex : ∃ x ∈ X, x ∈ layerOf Ω' j X i ∧ InLayer D₀.toSeqDom Ω n m (x.cast D₀.size_eq_N0) := ⟨x, hx, hi, hm⟩
    exact ⟨him, hd hρ₀ hgr₀ hij him hex (fun e₁ ↦ (k₁ e₁).1) fun e₁ ↦ (k₂ e₁).1, hd hρ₁ hgr₁ hij him hex (fun e₁ ↦ (k₁ e₁).2.1) fun e₁ ↦ (k₂ e₁).2.1,
      hd (r := fun i ↦ ρ₀ i / CJ) (fun i ↦ div_nonneg (hρ₀ i) (zero_le_one.trans hCJ)) hgrJ hij him hex (fun e₁ ↦ (k₁ e₁).2.2) fun e₁ ↦ (k₂ e₁).2.2⟩
  · -- `V = e^{ia₀A''}U`
    intro μ y hy
    obtain ⟨x, rfl⟩ := hsite y
    have hb := (cast_mem_bondsOf_fineSet_iff hX).1 hy
    have hx := (mem_bondsIn.1 hb).1
    rw [Config.cast_apply_cast, Config.cast_apply_cast, Form1.cast_apply_cast, D₀.aC_toSeqDom, hVX _ hb, expU_movedForm ((h𝔡 hx μ).trans_lt (by norm_num)) ((hA₀ hb).trans_lt (by norm_num)), expMul, hUb hb, expMul, mul_assoc]
  · obtain ⟨x, rfl⟩ := hsite y
    rw [Config.cast_apply_cast]
    exact hV μ x
  · -- the form has its values in `𝔤^c`
    intro μ y hy
    obtain ⟨x, rfl⟩ := hsite y
    have hb := (cast_mem_bondsOf_fineSet_iff hX).1 hy
    have hx := (mem_bondsIn.1 hb).1
    have hAc : A' μ x ∈ G.lieC := by
      have h₁ := h.form_mem μ _ (hbY hb)
      rwa [Form1.cast_apply_cast] at h₁
    have nsm (Z : Matrix (Fin N) (Fin N) ℂ) : ‖(C.spacing 0 : ℂ) • Z‖ = C.spacing 0 * ‖Z‖ := by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg h₀.le]
    rw [Form1.cast_apply_cast, movedForm_apply]
    exact (G.lieCSubmodule hG).smul_mem _ (psi_mem_lieC hG ((G.lieCSubmodule hG).smul_mem _ (hF.form_mem _ hb)) ((G.lieCSubmodule hG).smul_mem _ hAc) ((nsm _).trans_lt ((h𝔡 hx μ).trans_lt (by norm_num)))
      ((nsm _).trans_lt ((hA₀ hb).trans_lt (by norm_num))))
  · -- the plaquettes
    intro i y hy μ ν hne hP
    obtain ⟨x, rfl⟩ := hsite y
    have hpx := (plaqIn_fineSet_cast_iff hX).1 hP
    obtain ⟨hx, hbμ, hbν, -⟩ := hcorner hpx
    obtain ⟨m, hm⟩ := hexm (x.cast D₀.size_eq_N0)
    obtain ⟨hij, hi⟩ := hlayer hx hy
    obtain ⟨h₁, h₂, -⟩ := hlay x hx i hij hi m hm
    have hq := h.plaq_pair m _ hm μ ν hne (plaqIn_mono D₀.toSeqDom hfin hP)
    rw [plaq_cast, D₀.a0_toSeqDom, D₀.sp_toSeqDom] at hq
    have hq' := hq.trans (mul_le_mul (mul_le_of_le_one_left (hρ₀ m) (hfac m).2) (pow_le_pow_left₀ (div_pos h₀ (C.spacing_pos m)).le (div_le_div_of_nonneg_left h₀.le (D.spacingAt_pos x) (C.spacing_monotone h₂)) 2) (sq_nonneg _) (hρ₀ m))
    have hm' (κ : Fin 4) (hκ' : κ = μ ∨ κ = ν) : (κ, x) ∈ bondsIn X := by rcases hκ' with rfl | rfl <;> assumption
    have h₃ := hs_plaq_expMul_sub_plaq_le (Ub := Ub) (A' := A') (𝔡 := 𝔡) (ρ := 2 * ρ x) (m := 1 / 1024) hUG (ha x) (fun κ hκ' ↦ hUb (hm' κ hκ')) (fun κ hκ' ↦ (mul_le_mul_of_nonneg_right (C.spacing_monotone h₂) (norm_nonneg _)).trans (hA (hm' κ hκ') hm))
      le_rfl (hρ₀ m) (hsm₀ m) (by linarith only [hρs x hx]) (mul_le_mul_of_nonneg_left (hF.unitNorm_le x hx) (by norm_num)) hq'
    have e₁ : plaq V μ ν x = plaq (expMul (C.spacing 0 : ℂ) 𝔡 Ub) μ ν x := plaq_congr_of_bondsIn hVX hpx
    rw [plaq_cast, plaq_cast, e₁, D₀.a0_toSeqDom, D₀.sp_toSeqDom, hεX hx]
    refine h₃.trans ?_
    have hi₀ := C.spacing_pos i
    have ha₀ := D.spacingAt_pos x
    have e₂ : 10 * (2 * ρ x) * (C.spacing 0 / D.spacingAt x) ^ 2 = 20 * ((C.spacing i / D.spacingAt x) ^ 2 * ρ x) * (C.spacing 0 / C.spacing i) ^ 2 := by
      field_simp
      ring
    rw [e₂]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_of_le_one (div_pos hi₀ ha₀).le ((div_le_one ha₀).2 (C.spacing_monotone h₁)) two_ne_zero) (hρ hx)) (by norm_num)) (sq_nonneg _)
  · -- the values of the form
    intro i y hy μ hb'
    obtain ⟨x, rfl⟩ := hsite y
    have hb := (cast_mem_bondsOf_fineSet_iff hX).1 hb'
    have hx := (mem_bondsIn.1 hb).1
    have h₁ := (mul_norm_movedForm_sub_le (U := U) (A' := A') (ha x) ((hF.unitNorm_le x hx).trans (hρs x hx)) le_rfl (hA₀ hb)).trans (mul_le_mul_of_nonneg_left (hF.unitNorm_le x hx) (by norm_num))
    have h₂ := hunit (k := 1) (t := ‖movedForm (C.spacing 0) 𝔡 A' μ x - A' μ x‖) (c := 2 * ρ x) (hsc hx hy) one_ne_zero (norm_nonneg _) (by rw [pow_one]; exact h₁)
    rw [pow_one] at h₂
    rw [Form1.cast_apply_cast, Form1.cast_apply_cast, D₀.sp_toSeqDom, hεX hx]
    linarith only [h₂]
  · -- the first differences of the form
    intro i y hy μ ν hP
    obtain ⟨x, rfl⟩ := hsite y
    have hpx := (plaqIn_fineSet_cast_iff hX).1 hP
    obtain ⟨hx, -, hbν, hbν'⟩ := hcorner hpx
    obtain ⟨m, hm⟩ := hexm (x.cast D₀.size_eq_N0)
    obtain ⟨hij, hi⟩ := hlayer hx hy
    obtain ⟨-, h₂, -⟩ := hlay x hx i hij hi m hm
    have hg : D.spacingAt x ^ 2 * ‖gradU (C.spacing 0 : ℂ) U A' (μ, ν) x‖ ≤ 1 / 1024 := by
      have h₃ := h.form_grad m _ hm μ ν (plaqIn_mono D₀.toSeqDom hfin hP)
      rw [D₀.sp_toSeqDom, D₀.aC_toSeqDom] at h₃
      change C.spacing m ^ 2 * ‖Dfw _ _ μ (Form1.cast D₀.size_eq_N0 A' ν) (x.cast D₀.size_eq_N0)‖ ≤ _ at h₃
      rw [Dfw_cast] at h₃
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (D.spacingAt_pos x).le (C.spacing_monotone h₂) 2) (norm_nonneg _)).trans (h₃.trans ((mul_le_of_le_one_left (hρ₁ m) (hfac m).2).trans (hsm₁ m)))
    have h₁ := (sq_mul_norm_gradU_movedForm_sub_le (A' := A') hUG (ha x) ((hF.unitNorm_le x hx).trans (hρs x hx)) le_rfl (hA₀ hbν) (hA₀ hbν') hg).trans (mul_le_mul_of_nonneg_left (hF.unitNorm_le x hx) (by norm_num))
    have h₃ := hunit (hsc hx hy) two_ne_zero (norm_nonneg _) h₁
    rw [D₀.sp_toSeqDom, D₀.aC_toSeqDom, hεX hx]
    change C.spacing i ^ 2 * ‖Dfw _ _ μ (Form1.cast D₀.size_eq_N0 (movedForm (C.spacing 0) 𝔡 A') ν) (x.cast D₀.size_eq_N0) - Dfw _ _ μ (Form1.cast D₀.size_eq_N0 A' ν) (x.cast D₀.size_eq_N0)‖ ≤ _
    rw [Dfw_cast, Dfw_cast]
    refine h₃.trans (le_of_eq (by ring))
  · intro μ ν y _ hP
    obtain ⟨x, rfl⟩ := hsite y
    rw [SecondEntryForms.cast_K_apply_cast]
    exact hF.isFormOf.K_mem x μ ν ((plaqIn_fineSet_cast_iff hX).1 hP)
  · intro μ ν y _ hP
    obtain ⟨x, rfl⟩ := hsite y
    rw [SecondEntryForms.cast_K_apply_cast, SecondEntryForms.cast_K_apply_cast]
    exact hF.isFormOf.K_antisymm x μ ν ((plaqIn_fineSet_cast_iff hX).1 hP)
  · intro i y hy μ ν _ hP
    obtain ⟨x, rfl⟩ := hsite y
    have hpx := (plaqIn_fineSet_cast_iff hX).1 hP
    rw [SecondEntryForms.cast_K_apply_cast, D₀.sp_toSeqDom]
    exact (hsize (hcorner hpx).1 hy).K_le x (Finset.mem_singleton_self x) μ ν hpx
  · intro i y hy μ ν y' γ _ hB hyy hd hγ
    obtain ⟨x, rfl⟩ := hsite y
    obtain ⟨x', rfl⟩ := hsite y'
    have h0 (q : Fin 4 × Fin 4) : (0 : Fin 4 → ℤ) ∈ squareOffsets q.1 q.2 := by simp [squareOffsets]
    have hK := (hsize (D₀.mem_of_pairBox_subset_toTorus (h0 (μ, ν)) hB) hy).K_holder
    rw [plaqCell_eq_squareOffsets] at hK
    rw [D₀.sp_toSeqDom, ← le_div_iff₀' (pow_pos (C.spacing_pos i) 2)]
    exact D₀.holderTerm_le_of_holderBoundOn h0 (g := fun q ↦ (F.cast D₀.size_eq_N0).K q.1 q.2) (fun q x ↦ SecondEntryForms.cast_K_apply_cast D₀.size_eq_N0 F _ _ x) hK (μ, ν) hB (Finset.mem_singleton_self x) hyy hd hγ
  · intro μ y hI
    obtain ⟨x, rfl⟩ := hsite y
    rw [SecondEntryForms.cast_p_apply_cast]
    exact hF.isFormOf.p_mem _ ((isInteriorBond_fineSet_cast_iff hX).1 hI)
  · intro i y hy μ hI
    obtain ⟨x, rfl⟩ := hsite y
    have hb := (isInteriorBond_fineSet_cast_iff hX).1 hI
    rw [SecondEntryForms.cast_p_apply_cast, D₀.sp_toSeqDom]
    exact (hsize (mem_bondsIn.1 (innerBondsIn_subset_bondsIn X hb)).1 hy).p_le (μ, x) hb (Finset.mem_singleton_self x)
  · -- the second entry
    intro μ y hI
    obtain ⟨x, rfl⟩ := hsite y
    have hb := (isInteriorBond_fineSet_cast_iff hX).1 hI
    have h₁ := hF.isFormOf.eq _ hb
    have h₂ : D0 (C.spacing 0 : ℂ) U F.ψ μ x = 0 := by rw [hF.ψ_eq]; simp [D0, Dfw, Ad]
    rw [h₂, add_zero, sub_eq_iff_eq_add'] at h₁
    rw [Form1.cast_apply_cast, Form1.cast_apply_cast, hJ' _ hb, hJ₀ _ hb, h₁, D₀.aC_toSeqDom, SecondEntryForms.Ds2_cast_apply_cast, SecondEntryForms.cast_p_apply_cast, add_assoc]

/-- **The explicit conditions of a pair with an excess** (Core `prop:membership-chain`, the sites (a)).  The argument `𝐔` with the current `𝐉₀` of its base `W₀` satisfies the explicit conditions for the scale `n` on
`Y ⊇ X`, with the factors `θc_{n,m}`; `𝔡` has the excess `ρ` on `X`, in the units `a(x)` of the sequence `D`; at a site `x` of `X` in the layer `i` of the domains `Ω'` of the scale `j ≤ n` and in the layer `m` of
the argument, `a_i ≤ a(x) ≤ a_m`, and the excess has the room `eq:excess-hypothesis`: `20C_JC_αρ(x) ≤ ϰ2^{-(n-m)}ρ_{0,m}` if `i = m`, and `(a_i/a(x))20C_JC_αρ(x) ≤ ϰρ_{0,i}` if `i < m`.  Then every
configuration `V` with values in `G^c` which is `e^{ia₀𝔡}𝐔` on the bonds of `X`, with the current of `e^{ia₀𝔡}𝐔`, satisfies the explicit conditions for the scale `j` on `X`. -/
theorem ExplicitConditions.of_isExcessOn (D₀ : DomainSeq C.toScales C.eM hD₀ R₀) (hG : G.LieInput) {β βd θ CJ Cα : ℝ} {ρ₀ ρ₁ : ℕ → ℝ} {n j : ℕ} {Ω : ℕ → Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))}
    {Y : Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))} {Ub U W₀ : Config N C.size} {J₀ A' 𝔡 : Form1 N C.size} {K : Form2 N (SequenceAverages.N0 D₀.toSeqDom)} {ψ : Form0 N (SequenceAverages.N0 D₀.toSeqDom)}
    {p : Form1 N (SequenceAverages.N0 D₀.toSeqDom)} (hL : 28 ≤ C.L) (hN : 4 < C.size) (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hβ₀ : 0 ≤ β) (hβ : β ≤ 1 / 4) (hβd : 0 ≤ βd) (hCJ : 1 ≤ CJ) (hCα : 1 ≤ Cα) (hρ₀ : ∀ i, 0 ≤ ρ₀ i)
    (hρ₁ : ∀ i, 0 ≤ ρ₁ i) (hgr₀ : RadiusGrowth ρ₀) (hgr₁ : RadiusGrowth ρ₁) (hα : ∀ i, ρ₀ i ≤ Cα * ρ₁ i) (hsm₀ : ∀ i, √N * ρ₀ i ≤ 1 / 512) (hsm₁ : ∀ i, ρ₁ i ≤ 1 / 1024)
    (h : ExplicitConditions D₀.toSeqDom G βd Ω n Y (fun m ↦ θ * layerFactor β n m) ρ₀ ρ₁ CJ (Ub.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 J₀) (U.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 A') K ψ p)
    (hΩ : Ω 0 = Set.univ) {X : Finset (Site C.size)} (hXY : C.toTorus X ⊆ Y) {ρ : Site C.size → ℝ} {F : SecondEntryForms N C.size} (hF : D.IsExcessOn hG X βd U Ub W₀ ρ 𝔡 F)
    (hJ₀ : ∀ b ∈ innerBondsIn X, J₀ b.1 b.2 = current (C.spacing 0 : ℂ) hG W₀ b.1 b.2) (hρs : ∀ x ∈ X, ρ x ≤ 1 / 1024) (hjn : j ≤ n) {Ω' : ℕ → Finset (Site C.size)}
    (hlay : ∀ x ∈ X, ∀ i ≤ j, x ∈ layerOf Ω' j X i → ∀ m, InLayer D₀.toSeqDom Ω n m (x.cast D₀.size_eq_N0) → i ≤ D.toDomSeq.sc x ∧ D.toDomSeq.sc x ≤ m ∧
      (i = m → 20 * CJ * Cα * ρ x ≤ min (β * θ / 2) ((1 - θ) * (1 - β)) * 2⁻¹ ^ (n - m) * ρ₀ m) ∧ (i < m → 20 * CJ * Cα * (C.spacing i / D.spacingAt x * ρ x) ≤ min (β * θ / 2) ((1 - θ) * (1 - β)) * ρ₀ i))
    {V : Config N C.size} {J' : Form1 N C.size} (hV : ∀ μ x, V μ x ∈ G.complexified) (hVX : EqOnBondsIn X V (expMul (C.spacing 0 : ℂ) 𝔡 Ub))
    (hJ' : ∀ b ∈ innerBondsIn X, J' b.1 b.2 = current (C.spacing 0 : ℂ) hG (expMul (C.spacing 0 : ℂ) 𝔡 Ub) b.1 b.2) :
    ExplicitConditions D₀.toSeqDom G βd (fun l ↦ C.toTorus (Ω' l)) j (C.toTorus X) (fun i ↦ if j < n then θ * layerFactor β j i else layerFactorPlus θ β n i) ρ₀ ρ₁ CJ (V.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 J')
      (U.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 (movedForm (C.spacing 0) 𝔡 A')) (K + (F.cast D₀.size_eq_N0).K) ψ (p + (F.cast D₀.size_eq_N0).p) :=
  .of_isExcessOn_factor D₀ hG hL hN hθ hθ₁ hβ₀ hβ hβd hCJ hCα hρ₀ hρ₁ hgr₀ hgr₁ hα hsm₀ hsm₁ h hΩ hXY hF hJ₀ hρs (fun hr hgr _ _ hij him _ _ ht ht' ↦ layerFactor_mul_add_le hL hθ hθ₁ hβ₀ hβ hij hjn him hr hgr ht ht') hlay hV hVX hJ'

/-- **The room of a pair with an excess at a lower scale** (Core `prop:membership-chain`, `prop:chain-membership`(iii)): under the hypotheses of `ExplicitConditions.of_isExcessOn`, for a scale `j < n` the explicit conditions hold with the factors `θc_{j,i} - ⅛θβ2^{-(n-i)}`: the room between the
factors of the scales `j` and `n` is at least twice the room which the excess takes. -/
theorem ExplicitConditions.of_isExcessOn_room (D₀ : DomainSeq C.toScales C.eM hD₀ R₀) (hG : G.LieInput) {β βd θ CJ Cα : ℝ} {ρ₀ ρ₁ : ℕ → ℝ} {n j : ℕ} {Ω : ℕ → Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))}
    {Y : Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))} {Ub U W₀ : Config N C.size} {J₀ A' 𝔡 : Form1 N C.size} {K : Form2 N (SequenceAverages.N0 D₀.toSeqDom)} {ψ : Form0 N (SequenceAverages.N0 D₀.toSeqDom)}
    {p : Form1 N (SequenceAverages.N0 D₀.toSeqDom)} (hL : 28 ≤ C.L) (hN : 4 < C.size) (hθ : 0 ≤ θ) (hθ₁ : θ ≤ 1) (hβ₀ : 0 ≤ β) (hβ : β ≤ 1 / 4) (hβd : 0 ≤ βd) (hCJ : 1 ≤ CJ) (hCα : 1 ≤ Cα) (hρ₀ : ∀ i, 0 ≤ ρ₀ i)
    (hρ₁ : ∀ i, 0 ≤ ρ₁ i) (hgr₀ : RadiusGrowth ρ₀) (hgr₁ : RadiusGrowth ρ₁) (hα : ∀ i, ρ₀ i ≤ Cα * ρ₁ i) (hsm₀ : ∀ i, √N * ρ₀ i ≤ 1 / 512) (hsm₁ : ∀ i, ρ₁ i ≤ 1 / 1024)
    (h : ExplicitConditions D₀.toSeqDom G βd Ω n Y (fun m ↦ θ * layerFactor β n m) ρ₀ ρ₁ CJ (Ub.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 J₀) (U.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 A') K ψ p)
    (hΩ : Ω 0 = Set.univ) {X : Finset (Site C.size)} (hXY : C.toTorus X ⊆ Y) {ρ : Site C.size → ℝ} {F : SecondEntryForms N C.size} (hF : D.IsExcessOn hG X βd U Ub W₀ ρ 𝔡 F)
    (hJ₀ : ∀ b ∈ innerBondsIn X, J₀ b.1 b.2 = current (C.spacing 0 : ℂ) hG W₀ b.1 b.2) (hρs : ∀ x ∈ X, ρ x ≤ 1 / 1024) (hjn : j < n) {Ω' : ℕ → Finset (Site C.size)}
    (hlay : ∀ x ∈ X, ∀ i ≤ j, x ∈ layerOf Ω' j X i → ∀ m, InLayer D₀.toSeqDom Ω n m (x.cast D₀.size_eq_N0) → i ≤ D.toDomSeq.sc x ∧ D.toDomSeq.sc x ≤ m ∧
      (i = m → 20 * CJ * Cα * ρ x ≤ min (β * θ / 2) ((1 - θ) * (1 - β)) * 2⁻¹ ^ (n - m) * ρ₀ m) ∧ (i < m → 20 * CJ * Cα * (C.spacing i / D.spacingAt x * ρ x) ≤ min (β * θ / 2) ((1 - θ) * (1 - β)) * ρ₀ i))
    {V : Config N C.size} {J' : Form1 N C.size} (hV : ∀ μ x, V μ x ∈ G.complexified) (hVX : EqOnBondsIn X V (expMul (C.spacing 0 : ℂ) 𝔡 Ub))
    (hJ' : ∀ b ∈ innerBondsIn X, J' b.1 b.2 = current (C.spacing 0 : ℂ) hG (expMul (C.spacing 0 : ℂ) 𝔡 Ub) b.1 b.2) :
    ExplicitConditions D₀.toSeqDom G βd (fun l ↦ C.toTorus (Ω' l)) j (C.toTorus X) (fun i ↦ θ * layerFactor β j i - θ * β / 8 * 2⁻¹ ^ (n - i)) ρ₀ ρ₁ CJ (V.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 J')
      (U.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 (movedForm (C.spacing 0) 𝔡 A')) (K + (F.cast D₀.size_eq_N0).K) ψ (p + (F.cast D₀.size_eq_N0).p) :=
  .of_isExcessOn_factor D₀ hG hL hN hθ hθ₁ hβ₀ hβ hβd hCJ hCα hρ₀ hρ₁ hgr₀ hgr₁ hα hsm₀ hsm₁ h hΩ hXY hF hJ₀ hρs (fun hr hgr _ _ hij him _ _ ht ht' ↦ layerFactor_mul_add_le_room hL hθ hθ₁ hβ₀ hβ hij hjn him hr hgr ht ht') hlay hV hVX hJ'

end CoreLean.WilsonLoop
