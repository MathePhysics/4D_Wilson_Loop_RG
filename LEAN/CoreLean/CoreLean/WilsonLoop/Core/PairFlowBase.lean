module

public import CoreLean.WilsonLoop.Core.BaseFromMinimiser
public import CoreLean.WilsonLoop.Core.CriticalBaseRoots
public import CoreLean.WilsonLoop.Core.JoinedPairs
public import CoreLean.WilsonLoop.Core.LeastSupport

/-!
# The pairs of the constructions as bases of the flow

Core, `lem:root-base`, `def:chain-base`(iii), `prop:membership-through`: a pair of `𝔈_n(Y; θρ)` is formed over a root, whose base is a minimiser at complex data near regular data, and it carries the form of this base with the bounds of its label.  In a localised setting inside the label the configuration `e^{ia₀𝐒}U` with this form is a base of
`lem:collar-flow`.

## Main statements

* `MinimiserConstants.IsMinimiserBase.mono_domains`: the domain `Λ₀` is not read.
* `HasSupportMovedMinimiser.exists_holds_of_mem_stepRoots`: **the base of every root of a step is a minimiser at complex data**, on each label below that of the root.
* `HasSupportMovedMinimiser.exists_isFlowBase_of_mem_formedSet`: **the base of a pair of the constructions is a base of the flow**.

## References

* Core `def:evaluation-pairs`, `def:chain-base`, `lem:root-base`.
-/

@[expose] public section

open Finset

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo RetainedVariational SupportField SmallFieldBlocks Blocks LatticeKappa Transports Lattices SeqDom SequenceAverages PairConcrete RetainedSmallField

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {hr : G.IsLogRadius r} {hG : G.LieInput} {L : ℕ} {K : MinimiserConstants G r L} {Kd : BackgroundFieldNumbers}

omit [NeZero N] [CompactSpace G.carrier] in
/-- The form of a base reads the configuration on the bonds of the domain only. -/
theorem IsBaseForm.congr_config {S : SeqDom} {β : ℝ} {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {j : ℕ} {X : Set (Tor (ellT S.L S.mT))} {t : ℕ → ℝ} {W W' U : Config N (SequenceAverages.N0 S)} {B : Form1 N (SequenceAverages.N0 S)} (h : IsBaseForm G β Ω j X t W U B)
    (hW : ∀ μ x, x ∈ SequenceOperators.bondsOf (fineSet S X) μ → W' μ x = W μ x) : IsBaseForm G β Ω j X t W' U B where
  rep μ x hx := (hW μ x hx).trans (h.rep μ x hx)
  form_mem := h.form_mem
  form_sup := h.form_sup
  form_grad := h.form_grad
  form_holder := h.form_holder

/-- **A base does not read the domain `Λ₀`**, which is the torus for every sequence. -/
theorem MinimiserConstants.IsMinimiserBase.mono_domains {S : Scales} {ϱ ε η : ℝ} {j : ℕ} {Λ Λ' : ℕ → Finset (Site S.size)} {X : Finset (Site S.size)} {U W : Config N S.size} (h : K.IsMinimiserBase hr hG Kd S ϱ ε η j Λ X U W) (hΛ : ∀ l, 1 ≤ l → l ≤ j → Λ' l ⊆ Λ l) : K.IsMinimiserBase hr hG Kd S ϱ ε η j Λ' X U W := by
  obtain ⟨e, he, R, hR, D, heM₁, T, Z, V, g, u, hfit, hD, rest⟩ := h
  refine ⟨e, he, R, hR, D, heM₁, T, Z, V, g, u, hfit, fun l hl ↦ ?_, rest⟩
  rcases Nat.eq_zero_or_pos l with rfl | hl₀
  · rw [D.Ω_zero]; exact subset_univ _
  · exact (hΛ l hl₀ hl).trans (hD l hl)

/-- **The base of a root of a step is a minimiser at complex data near regular data** (Core, `def:evaluation-pairs`(i), (ii), `lem:layer-base`), on each label below that of the root whose domain consists of cells of the lattice: for a configuration of a chain by the definition of the roots, for a critical gauge field because it is its own base. -/
theorem HasSupportMovedMinimiser.exists_holds_of_mem_stepRoots [ConnectedSpace G.carrier] (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) (hL : 3 ≤ L) :
    ∃ c ϱ : ℝ, 0 < c ∧ ∀ {nb : BaseNumbers}, nb.Kd = Kd → nb.ε ≤ c → 0 ≤ nb.η → ∀ {a : ℝ}, 0 ≤ a → a ≤ c → 2 * ((L : ℝ) ^ 2 * a) ≤ nb.ε → ∀ {C : CubeSystem}, C.L = L → ϱ ≤ ((27 * C.L ^ C.eM : ℕ) : ℝ) → nb.ϱ ≤ ((27 * C.L ^ C.eM : ℕ) : ℝ) → L * K.R₂ * K.M₁ ≤ C.L ^ C.eM →
      ∀ {R : ℕ} [NeZero R] (D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R) {α : ℕ → ℝ} {Kreg : ℝ} {reg : ℕ → ℝ} {q : Root D₀.toSeqDom N}, q ∈ stepRoots hG D₀.toSeqDom α (rootBases K hr hG nb Kreg reg D₀) →
        ∀ {j : ℕ} {Ω : ℕ → Set (Tor (ellT D₀.toSeqDom.L D₀.toSeqDom.mT))} {X : Finset (Site C.size)}, IsBelow q.P j Ω (C.toScales.toTorus X) → (∀ l ≤ j, α l ≤ a) → (rootBases K hr hG nb Kreg reg D₀).holds j Ω (C.toScales.toTorus X) q.P.U q.W := by
  obtain ⟨c, B, ϱ, hc, -, H⟩ := hS.exists_holds_of_mem_criticalRoots hK hL
  refine ⟨c, ϱ, hc, ?_⟩
  intro nb hKd hε hη a ha hac hdata C hCL hsize hϱ hM R _ D₀ α Kreg reg q hq j Ω X hb hα
  have hq' := restrict_mem_stepRoots (rootBases K hr hG nb Kreg reg D₀) hq hb
  have hcrit : selfRoot hG D₀.toSeqDom j Ω (C.toScales.toTorus X) q.P.U ∈ criticalRoots hG D₀.toSeqDom α (rootBases K hr hG nb Kreg reg D₀) := (exists_of_mem_stepRoots (rootBases K hr hG nb Kreg reg D₀) hq').1
  rcases hq'.2.2.2.2 with h | h
  · have h₁ : q.W = q.P.U := h
    rw [h₁]
    exact H (nb := { nb with τ := B * a }) hKd hε hη ha hac hdata le_rfl hCL hsize hϱ hM D₀ (Kreg := Kreg) (reg := reg) (selfRoot hG D₀.toSeqDom j Ω (C.toScales.toTorus X) q.P.U) hcrit fun _ ↦ ⟨hα, Or.inl ⟨X, rfl⟩⟩
  · exact h

/-- **The gauge field of a base is a base over itself** (Core, `lem:layer-base`(i)): if `W` is a base over the gauge field `U`, then `U` is one, with the same data and the same constants, since the minimiser at the real data of the centre is the field of the centre. -/
theorem HasSupportMovedMinimiser.isMinimiserBase_self (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) {S : Scales} {ϱ ε η : ℝ} {j : ℕ} {Λ : ℕ → Finset (Site S.size)} {X : Finset (Site S.size)} {U W : Config N S.size} (h : K.IsMinimiserBase hr hG Kd S ϱ ε η j Λ X U W)
    (hε : 0 ≤ ε) (hη : 0 ≤ η) (hCd' : Kd.Cd' * ε ≤ K.a₁v) : K.IsMinimiserBase hr hG Kd S ϱ ε η j Λ X U U := by
  obtain ⟨e, he, R, hR, D, heM₁, T, Z, V, g, u, hfit, hD, hT, hreg, hZ, -, -, hU, -⟩ := h
  have hZr : D.IsRegularCentre hr hG T.sites K.a₀v K.a₁v Z := DomainSeq.IsCentreAt.isRegularCentre (D := D) (W := T) (ε := ε) (V₀ := Z.data) hZ hS hK hfit.1 hfit.2.2.1 hfit.2.1 hε hCd' hreg
  refine ⟨e, he, R, hR, D, heM₁, T, Z, Z.data.toComplex, fun _ ↦ 1, u, hfit, hD, hT, hreg, hZ, fun _ _ ↦ GaugeGroup.IsMoveOn.self hG hη, fun _ ↦ ⟨0, (G.lieCSubmodule hG).zero_mem, norm_zero.le.trans hη, by rw [smul_zero, expU_zero]⟩, hU, ?_⟩
  rw [hZr.centredMinimiser_eq (V := Z.data.toComplex) fun _ _ _ _ _ ↦ rfl]
  simpa only [one_mul] using hU

/-- **The base of a pair of the constructions is a base of the flow** (Core, `def:chain-base`(iii), `lem:root-base`, `lem:reference-field`(ii)): there are `c > 0`, `A ≥ 1` and `ϱ₀`, depending on `G` and on the numbers of `thm:minimiser` and `thm:background-field` only, with the following property.  Let a pair of `𝔈_n(X₀; θρ)` over the gauge
field `U` carry the form `𝐒`, with the numbers `θρ₁ ≤ t̄`.  Let `U` be a reference field with the constant `t` in a localised setting whose domains lie in those of the label, and whose cubes lie in `X₀` at the sites outside of the layer zero and near the domain `Ω'₁`.  Then `e^{ia₀𝐒}U`, with `𝐒` continued by zero, is a base of `lem:collar-flow` with
the constant `A(t + t̄)`, if this number is at most the constant `ε` of the centres and the radius of the flow. The gauge field `U` is one too, over itself, with the form zero (Core, `lem:layer-base`(i)). -/
theorem HasSupportMovedMinimiser.exists_isFlowBase_of_mem_formedSet [ConnectedSpace G.carrier] (hS : HasSupportMovedMinimiser K hr hG Kd) (hK : K.IsMinimalOrbit hr hG) (hL : 28 ≤ L) (hav : K.a₀v ≤ baseRadius hr hG L) :
    ∃ c A ϱ₀ : ℝ, 0 < c ∧ 1 ≤ A ∧ ∀ {nb : BaseNumbers}, nb.Kd = Kd → 0 ≤ nb.ε → nb.ε ≤ c → 0 ≤ nb.η → A * nb.η ≤ nb.ε → ϱ₀ ≤ nb.ϱ → ∀ {C : CubeSystem}, C.L = L → nb.ϱ ≤ ((27 * C.L ^ C.eM : ℕ) : ℝ) → L * K.R₂ * K.M₁ ≤ C.L ^ C.eM →
      ∀ {e e' : ℕ} {he : e ≤ C.toScales.mT} {he' : e' ≤ C.toScales.mT} {R R' : ℕ} [NeZero R'] (𝔖 : LocalisedSetting he R he' R') {ν : FlowNumbers}, K.Fits 𝔖.D' → ϱ₀ ≤ ((R' * C.L ^ e' : ℕ) : ℝ) → L * K.R₂ * K.M₁ ≤ C.L ^ e' → 27 ≤ R' → ν.a₀v = K.a₀v → ν.a₁v = K.a₁v → 0 ≤ (1 + ν.βd) / 2 →
      ∀ {heM₁ : K.eM₁ ≤ C.toScales.mT + C.toScales.k}, 𝔖.IsSupport K.eM₁ heM₁ K.R₂ → ∀ {V : GField G C.size} {Z : MinimiserCentre G C.toScales} {t : ℝ}, IsReferenceField 𝔖 hG t (SupportField.restrict 𝔖.X V) → 0 ≤ t → t ≤ c → 𝔖.IsReferenceCentre hr hG ν (SupportField.restrict 𝔖.X V) Z →
      𝔖.D'.IsCentreAt hr hG 𝔖.Y K.a₀v K.a₁v Kd nb.ε Z.data Z →
      -- the pair
      ∀ {R₀ : ℕ} [NeZero R₀] (D₀ : DomainSeq C.toScales C.eM C.eM_le_mT R₀) {α : ℕ → ℝ} {Kreg : ℝ} {reg : ℕ → ℝ} {Q : PairSetting hG D₀.toSeqDom} {ρ : StepRadii} {s : PairSize} {p : PairData D₀.toSeqDom N × BaseForms N D₀.toSeqDom}, Q.βd = ν.βd → p ∈ formedSet Q ρ (stepRoots hG D₀.toSeqDom α (rootBases K hr hG nb Kreg reg D₀)) s →
      ∀ {n : ℕ} {Ωp : ℕ → Finset (Site C.size)} {X₀ : Finset (Site C.size)}, p.1.j = n → (∀ i, p.1.Ω i = C.toScales.toTorus (Ωp i)) → p.1.X = C.toScales.toTorus X₀ → p.1.U = V.toConfig.cast D₀.size_eq_N0 →
      ∀ {a tb : ℝ}, 0 ≤ a → a ≤ c → 2 * ((L : ℝ) ^ 2 * a) ≤ nb.ε → (∀ l ≤ n, α l ≤ a) → 0 ≤ tb → tb ≤ c → (∀ i ≤ n, ρ.factor s n i * ρ.ρ₁ i ≤ tb) →
      -- the label and the setting
      (∀ x ∈ 𝔖.Y, 𝔖.D.toDomSeq.sc x ≤ n ∧ x ∈ Ωp (𝔖.D.toDomSeq.sc x)) → (∀ l, 1 ≤ l → 𝔖.D'.Ω l ⊆ Ωp l) → (∀ l, n < l → 𝔖.D'.Ω l = ∅) → (∀ x ∈ 𝔖.Y, 𝔖.D.toDomSeq.sc x = 0 ∨ 𝔖.D.unitCube x ⊆ X₀) →
      (∀ x ∈ 𝔖.Y, ∀ y ∈ 𝔖.D'.Ω 1, dinf x y ≤ K.R₂ * C.L ^ K.eM₁ * C.L + C.L ^ K.eM₁ → 𝔖.D.unitCube x ⊆ X₀) → A * (t + tb) ≤ nb.ε → A * (t + tb) ≤ ν.radius →
      (∃ g₀ : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, 𝔖.IsFlowBase hG ν (SupportField.restrict 𝔖.X V) Z (A * (t + tb))
        ⟨expMul (C.spacing 0 : ℂ) (Form1.cast D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ fineSet D₀.toSeqDom p.1.X) p.2.base)) V.toConfig, Form1.cast D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ fineSet D₀.toSeqDom p.1.X) p.2.base), g₀⟩) ∧
      ∃ g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, 𝔖.IsFlowBase hG ν (SupportField.restrict 𝔖.X V) Z (A * (t + tb)) ⟨V.toConfig, 0, g⟩ := by
  obtain ⟨c₁, A, ϱ₁, hc₁, hA, hflow⟩ := hS.exists_isFlowBase_of_isBaseForm hK hL hav
  obtain ⟨c₂, ϱ₂, hc₂, hroot⟩ := hS.exists_holds_of_mem_stepRoots hK (by omega)
  obtain ⟨c₃, hc₃⟩ : ∃ c₃ : ℝ, c₃ = K.a₁v / (|Kd.Cd'| + 1) := ⟨_, rfl⟩
  have hd₀ : 0 < |Kd.Cd'| + 1 := add_pos_of_nonneg_of_pos (abs_nonneg _) one_pos
  have hc₃₀ : 0 < c₃ := hc₃ ▸ div_pos K.a₁v_pos hd₀
  refine ⟨min (min c₁ c₂) c₃, A, max ϱ₁ ϱ₂, lt_min (lt_min hc₁ hc₂) hc₃₀, hA, ?_⟩
  intro nb hKd hε hεc hη hηε hϱnb C hCL hϱ hM e e' he he' R R' _ 𝔖 ν hfit hsize hM' hR hν₀ hν₁ hβ heM₁ hT V Z t hU ht htc hZ hcen R₀ _ D₀ α Kreg reg Q ρ s p hQ hp n Ωp X₀ hpj hpΩ hpX hpU a tb ha hac haε hα htb htbc hρ hY hΩ' hΩ₀ hX hX₁ hAε hAν
  obtain ⟨⟨j, Ω, X, Ub, J, U⟩, F⟩ := p
  dsimp only at hpj hpΩ hpX hpU ⊢
  obtain rfl : Ω = fun i ↦ C.toScales.toTorus (Ωp i) := funext hpΩ
  subst hpj hpX hpU
  have hCd' : Kd.Cd' * nb.ε ≤ K.a₁v := by
    have e₁ : nb.ε ≤ K.a₁v / (|Kd.Cd'| + 1) := hc₃ ▸ hεc.trans (min_le_right _ _)
    calc Kd.Cd' * nb.ε ≤ (|Kd.Cd'| + 1) * nb.ε := mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) hε
      _ ≤ K.a₁v := (le_div_iff₀' hd₀).1 e₁
  replace hεc : nb.ε ≤ min c₁ c₂ := hεc.trans (min_le_left _ _)
  replace htc : t ≤ min c₁ c₂ := htc.trans (min_le_left _ _)
  replace hac : a ≤ min c₁ c₂ := hac.trans (min_le_left _ _)
  replace htbc : tb ≤ min c₁ c₂ := htbc.trans (min_le_left _ _)
  rw [le_min_iff] at hεc htc hac htbc
  obtain ⟨hϱ₁, hϱ₂⟩ := max_le_iff.1 hϱnb
  obtain ⟨⟨q, tw, P', hin, hform⟩, -⟩ := hp
  obtain ⟨hq, hb, hqU, -⟩ := hin.formed.shape
  dsimp only at hb hqU
  have hXt := D₀.ef_preimage_toTorus X₀
  -- the base of the root is a minimiser at complex data
  obtain ⟨Λ, Y, hΛ, hXY, hbase⟩ := hroot hKd hεc.2 hη ha hac.2 haε hCL (hϱ₂.trans hϱ) hϱ hM D₀ (Kreg := Kreg) (reg := reg) hq hb hα
  rw [← hqU, Config.cast_cast, Config.cast_rfl, hKd] at hbase
  have hXY' : X₀ ⊆ Y := Scales.toTorus_subset_toTorus_iff.1 hXY
  have hΛ' (l : ℕ) (hl : l ≤ j) {x : Site C.size} (hx : x ∈ Ωp l) (hx₀ : x ∈ X₀) : x ∈ Λ l := Scales.emb_mem_toTorus.1 (hΛ l hl ⟨Scales.emb_mem_toTorus.2 hx, Scales.emb_mem_toTorus.2 hx₀⟩)
  -- the form of the pair on the lattice of the label
  obtain ⟨B, hB⟩ : ∃ B : Form1 N C.size, B = Form1.cast D₀.size_eq_N0.symm F.base := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E : Form1 N C.size, E = Form1.cast D₀.size_eq_N0.symm (Form1.restrictOn (· ∈ fineSet D₀.toSeqDom (C.toScales.toTorus X₀)) F.base) := ⟨_, rfl⟩
  have hBF : Form1.cast D₀.size_eq_N0 B = F.base := by rw [hB, Form1.cast_cast, Form1.cast_rfl]
  have hmem {μ : Fin 4} {x : Site C.size} : x.cast D₀.size_eq_N0 ∈ SequenceOperators.bondsOf (fineSet D₀.toSeqDom (C.toScales.toTorus X₀)) μ ↔ (μ, x) ∈ bondsIn X₀ := cast_mem_bondsOf_fineSet_iff hXt
  have hEB : E = fun μ x ↦ if (μ, x) ∈ bondsIn X₀ then B μ x else 0 := by
    funext μ x
    have h₁ : E μ x = Form1.restrictOn (· ∈ fineSet D₀.toSeqDom (C.toScales.toTorus X₀)) F.base μ (x.cast D₀.size_eq_N0) := by rw [hE, Form1.cast_apply_eq]
    have h₂ : B μ x = F.base μ (x.cast D₀.size_eq_N0) := by rw [hB, Form1.cast_apply_eq]
    rw [h₁]
    by_cases hb' : (μ, x) ∈ bondsIn X₀
    · rw [ite_eq_left hb', h₂]
      exact Form1.restrictOn_apply_of_mem F.base ((cast_mem_bondsOf_fineSet_iff hXt).2 hb')
    · rw [ite_eq_right hb']
      exact Form1.restrictOn_apply_of_notMem F.base fun h ↦ hb' ((cast_mem_bondsOf_fineSet_iff hXt).1 h)
  obtain ⟨W, hW⟩ : ∃ W : Config N C.size, W = expMul (C.spacing 0 : ℂ) E V.toConfig := ⟨_, rfl⟩
  have hWV (b : Fin 4 × Site C.size) (hb' : b ∉ bondsIn X₀) : W b.1 b.2 = V.toConfig b.1 b.2 := by
    rw [hW, hEB]
    simp only [expMul, ite_eq_right (show (b.1, b.2) ∉ bondsIn X₀ from hb'), smul_zero, expU_zero, one_mul]
  have haC : aC D₀.toSeqDom = (C.spacing 0 : ℂ) := congrArg _ D₀.a0_toSeqDom
  have hrep (μ : Fin 4) (x : Site C.size) (hx : (μ, x) ∈ bondsIn X₀) : q.W μ (x.cast D₀.size_eq_N0) = W μ x := by
    have h₁ := hform.form.rep μ _ (hmem.2 hx)
    dsimp only at h₁
    rw [h₁, hW, hEB, haC]
    simp only [expMul, ite_eq_left hx, Config.cast_apply_cast]
    rw [hB, Form1.cast_apply_eq]
  have hformW : IsBaseForm (S := D₀.toSeqDom) G ((1 + ν.βd) / 2) (fun i ↦ C.toScales.toTorus (Ωp i)) j (C.toScales.toTorus X₀) (fun i ↦ ρ.factor s j i * ρ.ρ₁ i) (W.cast D₀.size_eq_N0) (V.toConfig.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 B) := by
    have h : IsBaseForm (S := D₀.toSeqDom) G ((1 + ν.βd) / 2) (fun i ↦ C.toScales.toTorus (Ωp i)) j (C.toScales.toTorus X₀) (fun i ↦ ρ.factor s j i * ρ.ρ₁ i) q.W (V.toConfig.cast D₀.size_eq_N0) F.base := by
      rw [← hQ]; exact hform.form
    rw [hBF]
    refine h.congr_config fun μ x hx ↦ ?_
    obtain ⟨y, rfl⟩ : ∃ y : Site C.size, x = y.cast D₀.size_eq_N0 := ⟨x.cast D₀.size_eq_N0.symm, (Site.cast_cast_symm D₀.size_eq_N0 x).symm⟩
    rw [Config.cast_apply_cast]
    exact (hrep μ y (hmem.1 hx)).symm
  have hbaseW : K.IsMinimiserBase hr hG Kd C.toScales nb.ϱ nb.ε nb.η j Λ X₀ V.toConfig W :=
    (hbase.mono le_rfl le_rfl (fun _ _ ↦ Subset.rfl) hXY').congr (.refl _ _) fun b hb' ↦ by
      rw [Config.cast_apply_eq]; exact (hrep b.1 b.2 hb').symm
  -- the least support
  obtain ⟨T, hTY⟩ := hT
  obtain ⟨T', hT', hT'₁⟩ := 𝔖.D'.exists_leastSupport heM₁ K.R₂
  have hT'Y : T'.sites ⊆ 𝔖.Y := hTY ▸ hT' T
  have hcube (x : Site C.size) (hx : x ∈ T'.sites) : 𝔖.D.unitCube x ⊆ X₀ := by
    obtain ⟨y, hy, hxy⟩ := hT'₁ x hx
    exact hX₁ x (hT'Y hx) y hy hxy
  have hT'X (x : Site C.size) (hx : x ∈ T'.sites) : x ∈ X₀ := hcube x hx (DomainSeq.self_mem_unitCube x)
  obtain ⟨Λ₁, hΛ₁⟩ : ∃ Λ₁ : ℕ → Finset (Site C.size), ∀ l, Λ₁ l = if l = 0 then univ else Λ l := ⟨_, fun _ ↦ rfl⟩
  have hmemΛ (l : ℕ) (hl : l ≤ j) {x : Site C.size} (hx : 1 ≤ l → x ∈ Ωp l ∧ x ∈ X₀) : x ∈ Λ₁ l := by
    rw [hΛ₁]
    split_ifs with h
    · exact mem_univ x
    · obtain ⟨h₁, h₂⟩ := hx (Nat.one_le_iff_ne_zero.2 h)
      exact hΛ' l hl h₁ h₂
  have hR₂ : 1 ≤ K.R₂ := by
    have := K.twentyOne_mul_le_R₂
    omega
  have hcol : 𝔖.D'.HasCollar T'.sites := (hK.minimiserHyp hfit T').hasCollar
  have hanti (i k : ℕ) (hik : i ≤ k) (hk : k ≤ j) : C.toScales.toTorus (Ωp k) ⊆ C.toScales.toTorus (Ωp i) := by
    induction k, hik using Nat.le_induction with
    | base => exact subset_rfl
    | succ k _ ih => exact (hb.anti k (by omega)).trans (ih (by omega))
  have hlay (x : Site C.size) (hx : x ∈ 𝔖.Y) (i : ℕ) (hi : InLayer D₀.toSeqDom (fun i ↦ C.toScales.toTorus (Ωp i)) j i (x.cast D₀.size_eq_N0)) : 𝔖.D.toDomSeq.sc x ≤ i := by
    by_contra h
    rw [not_le] at h
    obtain ⟨h₁, h₂⟩ := hY x hx
    refine hi.notMem (h.trans_le h₁) ?_
    rw [D₀.ef_eq_emb]
    have h₃ : C.toScales.emb x ∈ C.toScales.toTorus (Ωp (𝔖.D.toDomSeq.sc x)) := Scales.emb_mem_toTorus.2 h₂
    rw [Site.cast_cast, Site.cast_rfl]
    exact hanti (i + 1) _ h h₁ h₃
  -- a base of the flow for every form with these bounds
  have key (W' : Config N C.size) (B' : Form1 N C.size) (τ : ℕ → ℝ) (hτ : ∀ i ≤ j, τ i ≤ tb)
      (hB' : IsBaseForm (S := D₀.toSeqDom) G ((1 + ν.βd) / 2) (fun i ↦ C.toScales.toTorus (Ωp i)) j (C.toScales.toTorus X₀) τ (W'.cast D₀.size_eq_N0) (V.toConfig.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 B'))
      (hW' : ∀ b : Fin 4 × Site C.size, b ∉ bondsIn X₀ → W' b.1 b.2 = V.toConfig b.1 b.2) (hm : K.IsMinimiserBase hr hG Kd C.toScales nb.ϱ nb.ε nb.η j Λ X₀ V.toConfig W') :
      ∃ g : Site C.size → (Matrix (Fin N) (Fin N) ℂ)ˣ, 𝔖.IsFlowBase hG ν (SupportField.restrict 𝔖.X V) Z (A * (t + tb)) ⟨W', fun μ x ↦ if (μ, x) ∈ bondsIn X₀ then B' μ x else 0, g⟩ := by
    have hm₁ : K.IsMinimiserBase hr hG Kd C.toScales nb.ϱ nb.ε nb.η j Λ₁ X₀ V.toConfig W' := hm.mono_domains fun l hl _ ↦ by
      rw [hΛ₁, ite_eq_right (by omega)]
    exact hflow hCL C.two_le_mT 𝔖 (ν := ν) hfit ((le_max_left _ _).trans hsize) hM' hR hν₀ hν₁ hβ T T' hTY hT'Y (fun b _ hb' ↦ T'.sc_eq_zero_of_notMem_bondsIn hR₂ hb') hε hεc.1 hU ht htc.1 hZ hcen D₀ (V := V) (W := W') (B := B') (τ := τ)
      (eqOnBondsIn_toConfig_extend_restrict 𝔖.X V 1).symm hB' hb.zero htb htbc.1 hτ hX (fun b _ hb' ↦ hW' b hb') hlay hϱ₁ hη hηε hm₁ hcube (fun l hl x hx ↦ hmemΛ l hl fun hl₁ ↦ ⟨hΩ' l hl₁ hx, hT'X x (hcol.Ω_one_subset (𝔖.D'.Ω_anti hl₁ hx))⟩) hΩ₀
      (fun x hx ↦ ⟨(hY x (hT'Y hx)).1, hmemΛ _ (hY x (hT'Y hx)).1 fun _ ↦ ⟨(hY x (hT'Y hx)).2, hT'X x hx⟩⟩) hAε hAν
  refine ⟨?_, ?_⟩
  · obtain ⟨g₀, hg₀⟩ := key W B (fun i ↦ ρ.factor s j i * ρ.ρ₁ i) hρ hformW hWV hbaseW
    refine ⟨g₀, ?_⟩
    rw [← hE, ← hW, hEB]
    exact hg₀
  · -- the gauge field over itself, with the form zero
    have hzero : (fun (μ : Fin 4) (x : Site C.size) ↦ if (μ, x) ∈ bondsIn X₀ then (0 : Form1 N C.size) μ x else 0) = (0 : Form1 N C.size) := by
      funext μ x
      exact ite_self (0 : Matrix (Fin N) (Fin N) ℂ)
    have hcast : Form1.cast D₀.size_eq_N0 (0 : Form1 N C.size) = 0 := by
      funext μ x
      rw [Form1.cast_apply_eq]
      rfl
    have hform₀ : IsBaseForm (S := D₀.toSeqDom) G ((1 + ν.βd) / 2) (fun i ↦ C.toScales.toTorus (Ωp i)) j (C.toScales.toTorus X₀) (fun _ ↦ tb) (V.toConfig.cast D₀.size_eq_N0) (V.toConfig.cast D₀.size_eq_N0) (Form1.cast D₀.size_eq_N0 (0 : Form1 N C.size)) := by
      rw [hcast]
      exact IsBaseForm.zero (S := D₀.toSeqDom) (U := V.toConfig.cast D₀.size_eq_N0) rfl fun _ _ ↦ htb
    obtain ⟨g, hg⟩ := key V.toConfig 0 (fun _ ↦ tb) (fun _ _ ↦ le_rfl) hform₀ (fun _ _ ↦ rfl)
      (hS.isMinimiserBase_self hK hbaseW hε hη hCd')
    rw [hzero] at hg
    exact ⟨g, hg⟩

end CoreLean.WilsonLoop

end
