module

public import CoreLean.LADomGauge
public import CoreLean.LAFieldRepCongr
public import CoreLean.LAJLocal
public import CoreLean.SecondEntry12
public import CoreLean.WilsonLoop.Core.ParameterFamilyFrames
public import CoreLean.WilsonLoop.Core.ParameterFamilyNorm

/-!
# The fields with parameters read the second entry of a quadruple, and not its forms

The operators with parameters are formed at a quadruple `(U, K, ψ, p)`, which stands for the pair
`(U, 𝐉)` with `𝐉 = D^*K + Dψ + p`.  By Core `lem:second-entry`(i) the terms of the walk families are
functions of the pair.  This file makes this a property of the families of a sequence of domains and
derives it for the function `𝓗°(s; 𝔟)` and for the function `𝓗_𝔧(s; 𝔟)` with a source.

## Main definitions

* `ParameterFamilies.IsPairFunction`: the terms of the three families read `𝐉` and not `(K, ψ, p)`.
* `ParameterFamilies.SamePairOn`: two quadruples of one pair on a set of sites.

## Main statements

* `ParameterFamilies.IsPairFunction.solution_eq`, `.field_eq`: the functions `𝓗(s; 𝔟)` and
  `𝓗°(s; 𝔟)` are the same at two quadruples of one pair on `Y(σ)`.
* `ParameterFamilies.IsPairFunction.isSmallSource_and_sourceSolution_eq`: the same for the function
  `𝓗_𝔧(s; 𝔟)` with a source, and for the smallness of the source term.
* `ParameterFamilies.IsPairFunction.framedField_eq`, `.framedSourceSolution_eq`: the functions in a
  frame are the same in two frames of one pair whose transition has values in `G`.

## Implementation notes

* **The property is not a field of `ParameterFamilies`**, and not one of
  `LocalisationWalkConstants.IsSupplied`: the results on the fields which do not compare two
  divergence forms do not need it.  The families which are constructed from the walks have it
  (`exists_localisationWalkConstants_suppliesFamiliesWith_isPairFunction`).
* **Which bonds are compared.**  The configurations agree on the bonds of `Y(σ)`, and the second
  entries at its interior bonds, those whose six plaquettes lie in `Y(σ)`.  Upstream's
  `paramField_rep_congr`, on which the proof rests, compares configurations on the whole torus.
  They are first replaced by `1` at the bonds which are not bonds of `Y(σ)`.

## References

* Core `lem:second-entry`(i), `eq:same-second-entry`, `prop:parameter-field`(iv), (vi),
  `def:chain-fields`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices RetainedSmallField SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal
  WalkFamilies

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

namespace ParameterFamilies

variable {hG : G.LieInput} {T : SeqDom} {m n : ℕ} {κ : ℝ}

/-- **The terms of the three families read the second entry of a quadruple, and not its forms**
(Core `lem:second-entry`(i), `eq:same-second-entry`): at two quadruples with one configuration in
`Gᶜ` and antisymmetric `K`, which are admissible on the set `X(ω)` of the walk and have the same
second entry at the interior bonds of `X(ω)`, the terms are the same. -/
structure IsPairFunction (E : ParameterFamilies T hG m n κ) : Prop where
  /-- The block size of the walks is at least `L³`, so that the bonds on which the fields live are
  interior bonds of `Y(σ)`. -/
  three_le : 3 ≤ T.mM
  /-- The terms of `H`. -/
  H : GridMaps.SEProper (QXT (hM := E.hM) (hR := E.hR) G E.ccube E.cE E.RX E.γ E.β)
    (VOk G) E.ωH E.KH
  /-- The terms of `H₀`. -/
  H₀ : GridMaps.SEProper (QXT (hM := E.hM) (hR := E.hR) G E.ccube E.cE E.RX E.γ E.β)
    (VOk G) E.ω₀ E.K₀
  /-- The terms of `G̃`. -/
  Gt : GridMaps.SEProper (QXT (hM := E.hM) (hR := E.hR) G E.ccube E.cE E.RX E.γ E.β)
    (VOk G) E.ωT E.KT

variable {E : ParameterFamilies T hG m n κ} {Yc : Set (Tor (ellT T.L T.mT))}
  {σ : Finset (Tor (ellT T.L T.mT))} {s s' : Tor (ellT T.L T.mT) → ℂ} {Φ Φ' : Quad T N}
  {k k' : Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {𝔟 𝔟' : LBond T → Matrix (Fin N) (Fin N) ℂ} {𝔧 𝔧' : Form1 N (SequenceAverages.N0 T)}

omit [NeZero N] in
/-- **Two quadruples of one pair on a set `Y` of sites** (Core `eq:same-second-entry`): the
configurations agree on the bonds of `Y`, and the second entries `D^*K + Dψ + p` agree at the bonds
whose six plaquettes lie in `Y`. -/
structure SamePairOn (Y : Set (Site (SequenceAverages.N0 T))) (Φ Φ' : Quad T N) : Prop where
  /-- The configurations agree on the bonds of `Y`. -/
  config : ∀ μ x, x ∈ Y → x + unit _ μ ∈ Y → Φ.U μ x = Φ'.U μ x
  /-- The second entries agree at the interior bonds of `Y`. -/
  entry : ∀ μ x, IsInteriorBond T Y μ x → Φ.J μ x = Φ'.J μ x

open Classical in
/-- The quadruple with the configuration `1` at the bonds which are not bonds of `Y`. -/
private def cutConfig (Y : Set (Site (SequenceAverages.N0 T)))
    (U : Config N (SequenceAverages.N0 T)) : Config N (SequenceAverages.N0 T) :=
  fun μ x ↦ if x ∈ Y ∧ x + unit _ μ ∈ Y then U μ x else 1

/-- **Two quadruples of one pair on `Y(σ)` can be given one configuration with values in `Gᶜ`**, which
is `1` at the bonds which are not bonds of `Y(σ)`: nothing changes on `Y(σ)`, and the second entries
agree at its interior bonds. -/
private theorem exists_common_config (h : E.IsDefinedAt Yc σ s Φ) (h' : E.IsDefinedAt Yc σ s' Φ')
    (hΦ : SamePairOn (YSigma (S := T) m n Yc σ) Φ Φ')
    (hU : ∀ μ x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ →
      Φ.U μ x ∈ G.complexified) :
    ∃ V : Config N (SequenceAverages.N0 T), (∀ μ x, V μ x ∈ G.complexified) ∧
      Φ.EqOn ⟨V, Φ.K, Φ.ψ, Φ.p⟩ (YSigma (S := T) m n Yc σ) ∧
      Φ'.EqOn ⟨V, Φ'.K, Φ'.ψ, Φ'.p⟩ (YSigma (S := T) m n Yc σ) ∧
      E.IsDefinedAt Yc σ s ⟨V, Φ.K, Φ.ψ, Φ.p⟩ ∧ E.IsDefinedAt Yc σ s' ⟨V, Φ'.K, Φ'.ψ, Φ'.p⟩ ∧
      ∀ μ x, IsInteriorBond T (YSigma (S := T) m n Yc σ) μ x →
        (⟨V, Φ'.K, Φ'.ψ, Φ'.p⟩ : Quad T N).J μ x = (⟨V, Φ.K, Φ.ψ, Φ.p⟩ : Quad T N).J μ x := by
  classical
  set Y := YSigma (S := T) m n Yc σ
  set V := cutConfig Y Φ.U with hV
  have hVU {μ x} (hx : x ∈ Y) (hx' : x + unit _ μ ∈ Y) : V μ x = Φ.U μ x :=
    ite_eq_left ⟨hx, hx'⟩
  have h₁ : Φ.EqOn ⟨V, Φ.K, Φ.ψ, Φ.p⟩ Y :=
    ⟨fun _ _ ↦ rfl, fun _ _ hx hx' ↦ ⟨(hVU hx hx').symm, rfl⟩, fun _ _ _ _ _ _ _ ↦ rfl⟩
  have h₁' : Φ'.EqOn ⟨V, Φ'.K, Φ'.ψ, Φ'.p⟩ Y :=
    ⟨fun _ _ ↦ rfl, fun _ _ hx hx' ↦ ⟨((hVU hx hx').trans (hΦ.config _ _ hx hx')).symm, rfl⟩,
      fun _ _ _ _ _ _ _ ↦ rfl⟩
  refine ⟨V, fun μ x ↦ ?_, h₁, h₁',
    ⟨h.cells, h.norm_lt, h.lie, h.skew, admissible_QXT_eqOn _ _ _ _ _ _ h.adm h₁.symm⟩,
    ⟨h'.cells, h'.norm_lt, h'.lie, h'.skew, admissible_QXT_eqOn _ _ _ _ _ _ h'.adm h₁'.symm⟩,
    fun μ x hx ↦ ?_⟩
  · rw [hV, cutConfig]
    split_ifs with hx
    exacts [hU μ x hx.1 hx.2, one_mem _]
  · rw [← quadJ_congr_interior (Φ := ⟨V, Φ'.K, Φ'.ψ, Φ'.p⟩) (Φ' := Φ') hx
        (fun _ _ hy hy' ↦ (h₁'.2.1 _ _ hy hy').1) rfl rfl rfl,
      ← quadJ_congr_interior (Φ := ⟨V, Φ.K, Φ.ψ, Φ.p⟩) (Φ' := Φ) hx
        (fun _ _ hy hy' ↦ (h₁.2.1 _ _ hy hy').1) rfl rfl rfl]
    exact (hΦ.entry μ x hx).symm

/-- **The function `𝓗(s; 𝔟)` reads the second entry of the quadruple, and not its forms** (Core
`lem:second-entry`(i), `prop:parameter-field`(iv)). -/
theorem IsPairFunction.solution_eq (hE : E.IsPairFunction) (h : E.IsDefinedAt Yc σ s Φ)
    (h' : E.IsDefinedAt Yc σ s' Φ') (hΦ : SamePairOn (YSigma (S := T) m n Yc σ) Φ Φ')
    (hU : ∀ μ x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ →
      Φ.U μ x ∈ G.complexified)
    (hs : ∀ c ∈ σ, s c = s' c) (h𝔟 : E.IsSmallData Yc σ 1 𝔟) (h𝔟' : E.IsSmallData Yc σ 1 𝔟')
    (hbb : ∀ c : LBond T, c.val.2.1 ∈ region T m n Yc σ → 𝔟 c = 𝔟' c) :
    (E.solution Yc σ s Φ 𝔟).val = (E.solution Yc σ s' Φ' 𝔟').val := by
  obtain ⟨V, hVG, h₁, h₁', hd, hd', hJ⟩ := exists_common_config h h' hΦ hU
  have key := paramField_rep_congr hG hE.three_le E.le_top Yc σ hE.H hE.H₀ hE.Gt E.a₃ E.a₅
    (fun c ↦ s' c) (Φ := ⟨V, Φ.K, Φ.ψ, Φ.p⟩) (Φ' := ⟨V, Φ'.K, Φ'.ψ, Φ'.p⟩)
    ⟨hVG, fun _ _ _ ↦ h.skew _ _ _⟩ ⟨hVG, fun _ _ _ ↦ h'.skew _ _ _⟩ rfl (fun _ _ _ _ h ↦ h)
    subset_rfl hd.adm hd'.adm hJ (rowsOf _ 𝔟')
  rw [solution_congr h hd h₁ (fun _ _ ↦ rfl) h𝔟 h𝔟 fun _ _ ↦ rfl,
    solution_congr h' hd' h₁' (fun _ _ ↦ rfl) h𝔟' h𝔟' fun _ _ ↦ rfl,
    solution_congr hd ⟨hd.cells, hd'.norm_lt, hd.lie, hd.skew, hd.adm⟩
      ⟨fun _ _ ↦ rfl, fun _ _ _ _ ↦ ⟨rfl, rfl⟩, fun _ _ _ _ _ _ _ ↦ rfl⟩ hs h𝔟 h𝔟' hbb]
  exact congrArg Subtype.val key.symm

/-- The source term and the function with a source at two quadruples with one configuration, whose
second entries agree at the interior bonds of `Y(σ)`. -/
private theorem IsPairFunction.force_eq_and_sourceSolution_eq (hE : E.IsPairFunction)
    (hU : Φ'.U = Φ.U) (hOk : VOk G Φ) (hOk' : VOk G Φ') (hd : E.IsDefinedAt Yc σ s Φ)
    (hd' : E.IsDefinedAt Yc σ s Φ')
    (hJ : ∀ μ x, IsInteriorBond T (YSigma (S := T) m n Yc σ) μ x → Φ'.J μ x = Φ.J μ x) :
    E.force Yc σ s Φ' 𝔧 = E.force Yc σ s Φ 𝔧 ∧
      E.sourceSolution Yc σ s Φ' 𝔧 𝔟 = E.sourceSolution Yc σ s Φ 𝔧 𝔟 := by
  have hgood {I : Type} (ω : I → RWalk E.hD E.RW) (ι : I)
      (hι : walkParam m n Yc (extendParam σ fun c ↦ s c) (ω ι) ≠ 0) :
      WalkFamilies.Admissible E.hD E.RW (QXT (hM := E.hM) (hR := E.hR) G E.ccube E.cE E.RX E.γ E.β)
          (ω ι).X Φ ∧
        WalkFamilies.Admissible E.hD E.RW (QXT (hM := E.hM) (hR := E.hR) G E.ccube E.cE E.RX E.γ E.β)
          (ω ι).X Φ' ∧ GridMaps.JAgree (ω ι).X Φ Φ' := by
    have hX := walkParam_sub_YSigma E.le_top (ω ι) hι
    exact ⟨hd.adm.mono hX, hd'.adm.mono hX, fun μ x hsix ↦ hJ μ x (six_interior hX hsix)⟩
  have hops : E.operators Yc σ s Φ' = E.operators Yc σ s Φ := by
    unfold operators paramTripleOps
    rw [opParam_congr_proper hE.H m n Yc _ hOk hOk' hU fun ι hι ↦ hgood E.ωH ι hι,
      opParam_congr_proper hE.H₀ m n Yc _ hOk hOk' hU fun ι hι ↦ hgood E.ω₀ ι hι,
      opParam_congr_proper hE.Gt m n Yc _ hOk hOk' hU fun ι hι ↦ hgood E.ωT ι hι]
  have hf : E.force Yc σ s Φ' 𝔧 = E.force Yc σ s Φ 𝔧 := by rw [force, force, hops]
  refine ⟨hf, ?_⟩
  have hJ' : AgreeOnBonds (ZSigma E.hD m n Yc σ) (retainedTripleSource Φ.U (Φ.K, Φ.ψ, Φ.p))
      (retainedTripleSource Φ'.U (Φ'.K, Φ'.ψ, Φ'.p)) := fun μ x hx ↦
    hJ μ x (Z_bond_interior_cubes hE.three_le (fun _ _ h ↦ h) hx)
  unfold operators at hops
  unfold sourceSolution paramFieldSrc
  rw [hf, hops]
  rw [hU] at hJ' ⊢
  exact tripleSolCan_congr_source_on hG _ Φ.U hJ' _ E.a₃ E.a₅ _ _

/-- **The smallness of the source term reads the quadruple on `Y(σ)` only.** -/
private theorem IsSmallSource.congr_quadruple {a : ℝ} (ha : 0 ≤ a) (h : E.IsDefinedAt Yc σ s Φ)
    (h' : E.IsDefinedAt Yc σ s Φ') (hΦ : Φ.EqOn Φ' (YSigma (S := T) m n Yc σ))
    (h𝔟 : E.IsSmallSource Yc σ s Φ a 𝔧 𝔟) : E.IsSmallSource Yc σ s Φ' a 𝔧 𝔟 where
  mem := h𝔟.mem
  le := by
    refine le_trans (mul_le_mul_of_nonneg_left (add_le_add_right ?_ _)
      (mul_nonneg ha (Real.exp_pos _).le)) h𝔟.le
    rw [← force_congr h h' hΦ (fun _ _ ↦ rfl) fun _ _ _ ↦ rfl]
    set A := E.force Yc σ s Φ 𝔧
    have hA : formP (region T m n Yc σ) A.val = A.val := by
      funext μ x
      unfold formP
      split
      · rfl
      · next hx => exact (by_contra fun hne ↦ hx (zSigma_subset_region (space_ne_zero_mem A (Ne.symm hne))))
    have key := landauFieldNorm_formP_le (hD := E.hD) (RW := E.RW)
      (C := region T m n Yc σ) (fun _ _ _ _ h ↦ Or.inl h)
      (fun x i hx hx' ↦ (hΦ.2.1 i x hx hx').1.symm) A
    rwa [hA] at key

/-- **The function `𝓗_𝔧(s; 𝔟)` with a source reads the second entry of the quadruple, and not its
forms** (Core `lem:second-entry`(i), `prop:parameter-field`(iv), (vii)), and so does the smallness of
its source term. -/
theorem IsPairFunction.isSmallSource_and_sourceSolution_eq (hE : E.IsPairFunction) (h : E.IsDefinedAt Yc σ s Φ)
    (h' : E.IsDefinedAt Yc σ s' Φ') (hΦ : SamePairOn (YSigma (S := T) m n Yc σ) Φ Φ')
    (hU : ∀ μ x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ →
      Φ.U μ x ∈ G.complexified)
    (hs : ∀ c ∈ σ, s c = s' c) (h𝔟 : E.IsSmallSource Yc σ s Φ 1 𝔧 𝔟) :
    E.IsSmallSource Yc σ s' Φ' 1 𝔧 𝔟 ∧
      ∀ (𝔧' : Form1 N (SequenceAverages.N0 T)) (𝔟' : LBond T → Matrix (Fin N) (Fin N) ℂ),
        (∀ μ x, T.ef x ∈ region T m n Yc σ → 𝔧 μ x = 𝔧' μ x) →
        E.IsSmallSource Yc σ s' Φ' 1 𝔧' 𝔟' →
        (∀ c : LBond T, c.val.2.1 ∈ region T m n Yc σ → 𝔟 c = 𝔟' c) →
        (E.sourceSolution Yc σ s Φ 𝔧 𝔟).val = (E.sourceSolution Yc σ s' Φ' 𝔧' 𝔟').val := by
  obtain ⟨V, hVG, h₁, h₁', hd, hd', hJ⟩ := exists_common_config h h' hΦ hU
  have hds : E.IsDefinedAt Yc σ s ⟨V, Φ'.K, Φ'.ψ, Φ'.p⟩ :=
    ⟨hd.cells, hd.norm_lt, hd'.lie, hd'.skew, hd'.adm⟩
  obtain ⟨hf, hS⟩ := hE.force_eq_and_sourceSolution_eq (Φ := ⟨V, Φ.K, Φ.ψ, Φ.p⟩)
    (Φ' := ⟨V, Φ'.K, Φ'.ψ, Φ'.p⟩) (𝔧 := 𝔧) (𝔟 := 𝔟) rfl
    ⟨hVG, fun _ _ _ ↦ h.skew _ _ _⟩ ⟨hVG, fun _ _ _ ↦ h'.skew _ _ _⟩ hd hds hJ
  have hsm := h𝔟.congr_quadruple zero_le_one h hd h₁
  have hsm' : E.IsSmallSource Yc σ s ⟨V, Φ'.K, Φ'.ψ, Φ'.p⟩ 1 𝔧 𝔟 := by
    refine ⟨hsm.mem, ?_⟩
    rw [hf]
    exact hsm.le
  have hds' : E.IsDefinedAt Yc σ s Φ' :=
    ⟨h'.cells, h.norm_lt, h'.lie, h'.skew, h'.adm⟩
  have hsm₂ := hsm'.congr_quadruple zero_le_one hds hds' h₁'.symm
  have hf' : E.force Yc σ s Φ' 𝔧 = E.force Yc σ s' Φ' 𝔧 :=
    force_congr hds' h' ⟨fun _ _ ↦ rfl, fun _ _ _ _ ↦ ⟨rfl, rfl⟩, fun _ _ _ _ _ _ _ ↦ rfl⟩ hs
      fun _ _ _ ↦ rfl
  refine ⟨⟨hsm₂.mem, hf' ▸ hsm₂.le⟩, fun 𝔧' 𝔟' hj h𝔟' hbb ↦ ?_⟩
  rw [sourceSolution_congr h hd h₁ (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl) h𝔟 hsm fun _ _ ↦ rfl, ← hS]
  exact sourceSolution_congr hds h' h₁'.symm hs hj hsm' h𝔟' hbb

/-- **The function `𝓗°(s; 𝔟)` reads the second entry of the quadruple, and not its forms** (Core
`lem:second-entry`(i), `prop:parameter-field`(iv)). -/
theorem IsPairFunction.field_eq (hE : E.IsPairFunction) (h : E.IsDefinedAt Yc σ s Φ)
    (h' : E.IsDefinedAt Yc σ s' Φ') (hΦ : SamePairOn (YSigma (S := T) m n Yc σ) Φ Φ')
    (hU : ∀ μ x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ →
      Φ.U μ x ∈ G.complexified)
    (hs : ∀ c ∈ σ, s c = s' c) (h𝔟 : E.IsSmallData Yc σ 1 𝔟) (h𝔟' : E.IsSmallData Yc σ 1 𝔟')
    (hbb : ∀ c : LBond T, c.val.2.1 ∈ region T m n Yc σ → 𝔟 c = 𝔟' c) :
    E.field Yc σ s Φ 𝔟 = E.field Yc σ s' Φ' 𝔟' := by
  rw [field, field, hE.solution_eq h h' hΦ hU hs h𝔟 h𝔟' hbb, hE.solution_eq h h' hΦ hU hs
    (h𝔟.zero zero_le_one) (h𝔟'.zero zero_le_one) fun _ _ ↦ rfl]

variable {k k' : Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- Two frames of one pair on `Y(σ)`, whose transition has values in `G`: there is a quadruple `Ψ`
which is `Φ` in the frame `k'`, and which has on `Y(σ)` the pair of `Φ'`. -/
private theorem exists_transformed [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    (h : E.IsDefinedAt Yc σ s Φ)
    (hΦ : SamePairOn (YSigma (S := T) m n Yc σ) (Φ.gauge k) (Φ'.gauge k'))
    (hk : ∀ x ∈ YSigma (S := T) m n Yc σ, (k' x)⁻¹ * k x ∈ G.carrier) :
    ∃ Ψ : Quad T N, E.IsDefinedAt Yc σ s Ψ ∧
      AreFramesOn G (YSigma (S := T) m n Yc σ) Φ k Ψ k' ∧
      SamePairOn (YSigma (S := T) m n Yc σ) Ψ Φ' := by
  classical
  set Y := YSigma (S := T) m n Yc σ
  -- the quadruple of the first frame, transformed to the second one
  set u : Site (SequenceAverages.N0 T) → (Matrix (Fin N) (Fin N) ℂ)ˣ :=
    Y.piecewise (fun x ↦ (k' x)⁻¹ * k x) 1 with hu
  have huY {x} (hx : x ∈ Y) : u x = (k' x)⁻¹ * k x := Set.piecewise_eq_of_mem _ _ _ hx
  have huG (x) : u x ∈ G.carrier := by
    by_cases hx : x ∈ Y
    · exact huY hx ▸ hk x hx
    · rw [hu, Set.piecewise_eq_of_notMem _ _ _ hx]
      exact one_mem _
  have huk {x} (hx : x ∈ Y) (Z : Mat) : Ad (k' x) (Ad (u x) Z) = Ad (k x) Z := by
    rw [huY hx, ← Ad_mul, mul_inv_cancel_left]
  have hle := G.carrier_le_complexified
  have hΨ : E.IsDefinedAt Yc σ s (Φ.gauge u) :=
    h.gauge (fun x ↦ hle (huG x)) (admissible_QXT_gauge hG hle huG h.adm)
  have hconf {μ x} (hx : x ∈ Y) (hx' : x + unit _ μ ∈ Y) : (Φ.gauge u).U μ x = Φ'.U μ x := by
    have hc : k x * Φ.U μ x * (k (x + unit _ μ))⁻¹ = k' x * Φ'.U μ x * (k' (x + unit _ μ))⁻¹ :=
      hΦ.config μ x hx hx'
    change u x * Φ.U μ x * (u (x + unit _ μ))⁻¹ = _
    rw [huY hx, huY hx']
    calc (k' x)⁻¹ * k x * Φ.U μ x * ((k' (x + unit _ μ))⁻¹ * k (x + unit _ μ))⁻¹
        = (k' x)⁻¹ * (k x * Φ.U μ x * (k (x + unit _ μ))⁻¹) * k' (x + unit _ μ) := by group
      _ = Φ'.U μ x := by rw [hc]; group
  have hF : AreFramesOn G Y Φ k (Φ.gauge u) k' := by
    refine ⟨⟨fun x hx ↦ (huk hx _).symm, fun μ x hx hx' ↦ ⟨?_, (huk hx _).symm⟩,
      fun μ ν x hx _ _ _ ↦ (huk hx _).symm⟩, fun x hx ↦ hle (hk x hx), fun x hx Z ↦ ?_⟩
    · refine (hΦ.config μ x hx hx').trans ?_
      change k' x * Φ'.U μ x * _ = k' x * (Φ.gauge u).U μ x * _
      rw [hconf hx hx']
    · linarith [RetainedUnit.norm_Ad_G_le (hk x hx) Z, norm_nonneg Z]
  refine ⟨Φ.gauge u, hΨ, hF, fun _ _ ↦ hconf, fun μ x hx ↦ ?_⟩
  have hJ := hΦ.entry μ x hx
  rw [J_gauge, J_gauge] at hJ
  rw [J_gauge]
  change Ad (u x) (Φ.J μ x) = _
  rw [huY hx.1.1, Ad_mul]
  exact (congrArg _ hJ).trans (Ad_inv_Ad _ _)

/-- **The function `𝓗°` in a frame reads the second entry of the pair, and not its divergence form
or its frame** (Core `def:chain-fields`, with `lem:second-entry`(i) and
`prop:parameter-field`(iv), (vi)): it is the same in two frames of one pair on `Y(σ)` whose
transition has values in `G` there. -/
theorem IsPairFunction.framedField_eq [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    (hE : E.IsPairFunction) (h : E.IsDefinedAt Yc σ s Φ) (h' : E.IsDefinedAt Yc σ s' Φ')
    (hΦ : SamePairOn (YSigma (S := T) m n Yc σ) (Φ.gauge k) (Φ'.gauge k'))
    (hk : ∀ x ∈ YSigma (S := T) m n Yc σ, (k' x)⁻¹ * k x ∈ G.carrier)
    (hU : ∀ μ x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ →
      Φ'.U μ x ∈ G.complexified)
    (hs : ∀ c ∈ σ, s c = s' c)
    (hbb : ∀ c : LBond T, c.val.2.1 ∈ region T m n Yc σ → 𝔟 c = 𝔟' c)
    (h𝔟 : E.IsSmallData Yc σ 16 (gaugeRow k⁻¹ 𝔟))
    (h𝔟' : E.IsSmallData Yc σ 1 (gaugeRow k'⁻¹ 𝔟')) :
    E.framedField Yc σ s Φ k 𝔟 = E.framedField Yc σ s' Φ' k' 𝔟' := by
  obtain ⟨Ψ, hΨ, hF, hS⟩ := exists_transformed h hΦ hk
  rw [ParameterFamilies.framedField_eq h hΨ hF (fun _ _ ↦ rfl) hbb h𝔟 h𝔟', framedField, framedField]
  exact congrArg (AdF1 k') (hE.field_eq hΨ h' hS
    (fun μ x hx hx' ↦ hS.config μ x hx hx' ▸ hU μ x hx hx') hs h𝔟' h𝔟' fun _ _ ↦ rfl)

/-- **The function `𝓗_𝔧` with a source in a frame reads the second entry of the pair, and not its
divergence form or its frame** (Core `def:chain-fields`, with `lem:second-entry`(i) and
`prop:parameter-field`(iv), (vi), (vii)). -/
theorem IsPairFunction.framedSourceSolution_eq [CompactSpace G.carrier] [ConnectedSpace G.carrier]
    (hE : E.IsPairFunction) (h : E.IsDefinedAt Yc σ s Φ) (h' : E.IsDefinedAt Yc σ s' Φ')
    (hΦ : SamePairOn (YSigma (S := T) m n Yc σ) (Φ.gauge k) (Φ'.gauge k'))
    (hk : ∀ x ∈ YSigma (S := T) m n Yc σ, (k' x)⁻¹ * k x ∈ G.carrier)
    (hU : ∀ μ x, x ∈ YSigma (S := T) m n Yc σ → x + unit _ μ ∈ YSigma (S := T) m n Yc σ →
      Φ'.U μ x ∈ G.complexified)
    (hs : ∀ c ∈ σ, s c = s' c) (hj : ∀ μ x, T.ef x ∈ region T m n Yc σ → 𝔧 μ x = 𝔧' μ x)
    (hbb : ∀ c : LBond T, c.val.2.1 ∈ region T m n Yc σ → 𝔟 c = 𝔟' c)
    (h𝔟 : E.IsSmallSource Yc σ s Φ 16 (AdF1 k⁻¹ 𝔧) (gaugeRow k⁻¹ 𝔟))
    (h𝔟' : E.IsSmallSource Yc σ s' Φ' 1 (AdF1 k'⁻¹ 𝔧') (gaugeRow k'⁻¹ 𝔟')) :
    E.framedSourceSolution Yc σ s Φ k 𝔧 𝔟 = E.framedSourceSolution Yc σ s' Φ' k' 𝔧' 𝔟' := by
  obtain ⟨Ψ, hΨ, hF, hS⟩ := exists_transformed h hΦ hk
  have hS' : SamePairOn (YSigma (S := T) m n Yc σ) Φ' Ψ :=
    ⟨fun μ x hx hx' ↦ (hS.config μ x hx hx').symm, fun μ x hx ↦ (hS.entry μ x hx).symm⟩
  obtain ⟨hsm, hsol⟩ := hE.isSmallSource_and_sourceSolution_eq h' hΨ hS' hU
    (fun c hc ↦ (hs c hc).symm) h𝔟'
  rw [ParameterFamilies.framedSourceSolution_eq h hΨ hF (fun _ _ ↦ rfl) hj hbb h𝔟 hsm,
    framedSourceSolution, framedSourceSolution]
  exact congrArg (AdF1 k') (hsol _ _ (fun _ _ _ ↦ rfl) hsm fun _ _ ↦ rfl).symm

end ParameterFamilies

end CoreLean.WilsonLoop
