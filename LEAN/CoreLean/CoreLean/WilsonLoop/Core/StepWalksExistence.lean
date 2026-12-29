module

public import CoreLean.ParamExpFace
public import CoreLean.StepActSecond
public import CoreLean.StepActBg
public import CoreLean.StepActExists
public import CoreLean.WilsonLoop.Core.StepWalksOperators

@[expose] public section

/-!
# The existence of the walk families of a step — `lem:unit-form-walks`, `lem:unit-second-entry`,
`lem:square-root-walks`, `lem:logarithm-walks`, `thm:unit-lattice`(v)

The families are those of `WalkFamilies.ActStep`, which exists at every step
(`exists_actStep_rate`).  This file brings them into the form of `StepWalks.lean`.

## The numbers

The numbers `β` (the exponent of the local domains `𝔔^γ_v`) and `r_M` (the radius of the coordinate
settings) are given first.  Then come `γ_r` and the constants `C_U`, `δ_U`, `δ_I`, `2C^U_{inv}`,
`C_{1/2}`, `C_{log}`, the thresholds `c`, `a` of the numbers of the local domains and of `thm:walks`,
and the least exponent of the block size `M_w = L^{m_w}`; then, for each `m_w`, the constants `C_I`,
`γ_U`, and the lower bound `ϱ` of `M`; and at last `γ ≤ γ_U` and the step.  In the Core `M_w` is fixed
together with `β`, so that `C_I` and `γ_U` depend on `L`, `G`, and `β` only.

`ActStep` has the families at one choice of `c_cube`, `c_E`, `c_Γ`, `c'_Γ`, `a_w`.  The local domains
increase with these numbers (`qGam_subset`, `WalkFamilies.qGamXT_subset_of_le`), so that the same
families serve for all smaller numbers; the threshold `c` is therefore the smallest of them, `c'_Γ`.

## Main definitions

* `CoreLean.WilsonLoop.WalkNumbers`, `WalkNumbers.IsSmall`: the numbers of the local domains and of
  `thm:walks`, and their smallness; `WalkNumbers.qGam`, `WalkNumbers.qGamX`: the local domains
  `𝔔_Γ`, `𝔔_{ΓX}` with these numbers.
* `CoreLean.WilsonLoop.IsWalkStep`: the conditions of the Core on a step.

## Main statements

* `exists_isStepWalks`: the walk families of all steps with `10 M a_k < ℓ_𝕋` (upstream's condition,
  not the Core's), with the existence of the coordinate settings
  (`lem:unit-form-walks`(i)) and the bound `‖Γ_S(𝐔, 𝐉) - Γ_S(𝐔, 0)‖₂ ≤ ½` of
  `lem:unit-second-entry`(ii).

## References

* Core, `def:step-setting`, `def:parameter-operators`, `def:unit-walks`, `lem:unit-form-walks`,
  `eq:unit-inverse-constants`, `lem:unit-inverse-walks`, `lem:unit-second-entry`,
  `lem:square-root-walks`, `lem:logarithm-walks`, `thm:unit-lattice`(v).
-/

open scoped Matrix.Norms.L2Operator Matrix

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal WalkFamilies RetainedUnit
  MultiscaleAverages SFBounds BlockFormDirichlet PartitionUnity ContinuousLinearMap GridMaps

/-! ### The numbers of the walk families and the steps -/

/-- **The numbers of the local domains and of `thm:walks`** (Core, `def:unit-walks`,
`lem:block-extension`, `thm:walks`): `c_cube`, `c_E`, `c_Γ`, `c'_Γ` and `a_w`. -/
structure WalkNumbers where
  /-- `c_cube` of the local domains `𝔔_u`. -/
  ccube : ℝ
  /-- `c_E` of `𝔔_Y` (`lem:block-extension`). -/
  cE : ℝ
  /-- `c_Γ` of `𝔔_Γ` (`def:unit-walks`(i)). -/
  cGam : ℝ
  /-- `c'_Γ` of `𝔔'_Γ` (`def:unit-walks`(ii)). -/
  cGam' : ℝ
  /-- `a_w` of `thm:walks`. -/
  aw : ℝ

namespace WalkNumbers

/-- **The numbers are small**: `0 < c'_Γ ≤ c_Γ ≤ c_E ≤ c_cube ≤ c` and `0 < a_w ≤ a`. -/
structure IsSmall (d : WalkNumbers) (c a : ℝ) : Prop where
  /-- `0 < c'_Γ`. -/
  cGam'_pos : 0 < d.cGam'
  /-- `c'_Γ ≤ c_Γ`. -/
  cGam'_le : d.cGam' ≤ d.cGam
  /-- `c_Γ ≤ c_E`. -/
  cGam_le : d.cGam ≤ d.cE
  /-- `c_E ≤ c_cube`. -/
  cE_le : d.cE ≤ d.ccube
  /-- `c_cube ≤ c`. -/
  ccube_le : d.ccube ≤ c
  /-- `0 < a_w`. -/
  aw_pos : 0 < d.aw
  /-- `a_w ≤ a`. -/
  aw_le : d.aw ≤ a

/-- The numbers `c_cube = c_E = c_Γ = c'_Γ = c` and `a_w = a`. -/
def const (c a : ℝ) : WalkNumbers := ⟨c, c, c, c, a⟩

theorem isSmall_const {c a c' a' : ℝ} (hc : 0 < c) (hcc : c ≤ c') (ha : 0 < a) (haa : a ≤ a') :
    (const c a).IsSmall c' a' :=
  ⟨hc, le_rfl, le_rfl, le_rfl, hcc, ha, haa⟩

section Domains

variable {N : ℕ} {T : SeqDom}

/-- **`𝔔_Γ` with the numbers `d`** (upstream's `QGam`, `def:unit-walks`(i)), with `R_X = 50L`. -/
abbrev qGam (d : WalkNumbers) (G : GaugeGroup N) (hM : 12 ≤ T.L ^ T.mM) (hR : 12 * T.L ≤ T.R) :
    DomFamily (S := T) (hM := hM) (hR := hR) (N := N) :=
  QGam G d.ccube d.cE (50 * T.L) d.cGam

/-- **`𝔔_{ΓX}` with the numbers `d`** (upstream's `QGamXT`, `lem:unit-second-entry`), with
`R_X = 50L`, `R_W = 200L`, the scale `n` of the cubes `𝒟_n` and the numbers `γ`, `β` of
`𝔔^γ_v`.  The domains `𝔔^γ_v(□)` are upstream's `QvT`, which read the second entry on `□̃⁹` as
the Core's `lem:vertex-walks` does (upstream's `QGamX` is formed with `Qv`, which does not). -/
abbrev qGamX (d : WalkNumbers) (G : GaugeGroup N) (hM : 12 ≤ T.L ^ T.mM) (hR : 12 * T.L ≤ T.R)
    (n : ℕ) (γ β : ℝ) : DomFamily (S := T) (hM := hM) (hR := hR) (N := N) :=
  QGamXT G d.ccube d.cE (50 * T.L) d.cGam (200 * T.L) n d.cGam' γ β

/-- `𝔔_{ΓX} ⊆ 𝔔'_Γ`: with `IsWalkQuad.pair_qGam_of_subset_qGam'`, a quadruple of `𝔔_{ΓX}` gives
a pair `(𝐔, 0)` of `𝔔_Γ`. -/
theorem qGamX_subset_qGam' (d : WalkNumbers) (G : GaugeGroup N) (hM : 12 ≤ T.L ^ T.mM)
    (hR : 12 * T.L ≤ T.R) (n : ℕ) (γ β : ℝ) (q : Cube T hM hR) (r : ℕ) :
    d.qGamX G hM hR n γ β q r ⊆
      QGam' (hM := hM) (hR := hR) G d.ccube d.cE (50 * T.L) d.cGam (200 * T.L) n d.cGam' q r :=
  Set.inter_subset_left

end Domains

end WalkNumbers

/-- **The conditions of the Core on a step** (`def:step-setting`, `def:parameter-operators`(i),
`def:unit-walks`), for the walks with the block size `M_w = L^{m_w}`: the new sequence `S` has the
size `L`, the scale `n` is below `k` and `Ω_{n+2} = ∅`, the separation is `R ≥ 27`, the block size
`M = L^{m_M}` is at least `(20 + 2R_W)LM_w` with `R_W = 200L` and at least `ϱ`, and the separation
`27M/M_w` of the sequence of the walks is at least `R_w`.  (The Core's `20 M_w a_k < ℓ_𝕋` follows
from the bound on `M` and `m_M ≤ m_𝕋`.)  Upstream's families (`WalkFamilies.ActStep`) also need
`10 M a_k < ℓ_𝕋`, which the Core does not ask; the theorems which use them take it as a separate
hypothesis. -/
structure IsWalkStep (L mw : ℕ) (ϱ : ℝ) (Rw : ℕ) (S : SeqDom) (n : ℕ) : Prop where
  /-- The size of the sequence is `L`. -/
  L_eq : S.L = L
  /-- The scale is below `k`. -/
  lt_k : n < S.k
  /-- `Ω_{n+2} = ∅` (`def:step-setting`). -/
  Ω_eq_empty : S.Ω (n + 2) = ∅
  /-- The separation `R ≥ 27` (`def:step-setting`). -/
  le_R : 27 ≤ S.R
  /-- `M ≥ (20 + 2R_W)LM_w` (`def:parameter-operators`(i)). -/
  walkBlock_le : (20 + 2 * (200 * L)) * L * L ^ mw ≤ L ^ S.mM
  /-- `M ≥ ϱ`. -/
  le_blockSize : ϱ ≤ ((L ^ S.mM : ℕ) : ℝ)
  /-- The separation `27M/M_w` of the sequence of the walks is at least `R_w`. -/
  separation : Rw * L ^ mw ≤ 27 * L ^ S.mM

/-- A choice of a witness of an implication: if `p` gives an `a` with `q a`, there is an `a` which
has `q a` whenever `p` holds. -/
private theorem exists_imp_of_imp_exists {α : Sort*} [Nonempty α] {p : Prop} {q : α → Prop}
    (h : p → ∃ a, q a) : ∃ a, p → q a := by
  by_cases hp : p
  · obtain ⟨a, ha⟩ := h hp
    exact ⟨a, fun _ ↦ ha⟩
  · exact ⟨Classical.arbitrary α, fun h' ↦ (hp h').elim⟩

/-! ### The local domains increase with their numbers -/

section Mono

variable {N : ℕ} {G : GaugeGroup N} {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R}

variable (G) in
/-- **`𝔔_Y` is monotone in its numbers** `c_cube` and `c_E` (`lem:block-extension`); upstream's
`QY_mono_cE` is the case of `c_E`. -/
theorem _root_.CoreLean.WalkFamilies.qY_subset_of_le {ccube ccube' cE cE' : ℝ} (hc : ccube ≤ ccube')
    (hE : cE ≤ cE') (RX : ℕ) (q : Cube T hM hR) (r : ℕ) :
    QY (N := N) G ccube cE RX q r ⊆ QY G ccube' cE' RX q r := by
  intro Φ hΦ
  unfold QY at hΦ ⊢
  split_ifs at hΦ ⊢
  · exact ⟨qSmall_mono_c hc hΦ.1, qSmall_mono_c hE hΦ.2⟩
  · exact qSmall_mono_c hE hΦ
  · trivial

/-- `𝔔_Γ` increases with `c_cube`, `c_E`, `c_Γ`. -/
theorem qGam_subset {c c' cE cE' cG cG' : ℝ} (h₁ : c ≤ c') (h₂ : cE ≤ cE') (h₃ : cG ≤ cG') (RX : ℕ)
    (q : Cube T hM hR) (r : ℕ) :
    QGam (hM := hM) (hR := hR) (N := N) G c cE RX cG q r ⊆ QGam G c' cE' RX cG' q r := by
  have hY := qY_subset_of_le (hM := hM) (hR := hR) (N := N) G h₁ h₂ RX q
  intro Φ hΦ
  unfold QGam at hΦ ⊢
  split_ifs at hΦ ⊢
  · exact ⟨hY 0 hΦ.1, qSmall_mono_c h₃ hΦ.2⟩
  · exact hY r hΦ

variable (G) in
/-- **`𝔔'_Γ` is monotone in its numbers** `c_cube`, `c_E`, `c_Γ` and `c'_Γ` (here `cP`,
`def:unit-walks`(ii)); generalises upstream's `qGam'_mono`, the case of `c_E`, `c_Γ` and `c'_Γ`, to
`c_cube`. -/
theorem _root_.CoreLean.WalkFamilies.qGam'_subset_of_le {ccube ccube' cE cE' cGam cGam' cP cP' : ℝ}
    (hc : ccube ≤ ccube') (hE : cE ≤ cE') (hΓ : cGam ≤ cGam') (hP : cP ≤ cP') (RX RW n : ℕ)
    (q : Cube T hM hR) (r : ℕ) :
    QGam' (N := N) G ccube cE RX cGam RW n cP q r ⊆ QGam' G ccube' cE' RX cGam' RW n cP' q r := by
  intro Φ hΦ
  unfold QGam' at hΦ ⊢
  split_ifs at hΦ ⊢
  · exact qSmall_mono_c hP hΦ
  · exact qGam_subset hc hE hΓ RX q r hΦ

variable (G) in
/-- **`𝔔_{ΓX}` is monotone in its numbers** `c_cube`, `c_E`, `c_Γ`, `c'_Γ` (here `cP`) and `γ`
(`lem:unit-second-entry`); upstream's `QGamXT_mono_γ` is the case of `γ`. -/
theorem _root_.CoreLean.WalkFamilies.qGamXT_subset_of_le
    {ccube ccube' cE cE' cGam cGam' cP cP' γ γ' : ℝ} (hc : ccube ≤ ccube') (hE : cE ≤ cE')
    (hΓ : cGam ≤ cGam') (hP : cP ≤ cP') (hγ : γ ≤ γ') (RX RW n : ℕ) (β : ℝ) (q : Cube T hM hR)
    (r : ℕ) :
    QGamXT (N := N) G ccube cE RX cGam RW n cP γ β q r ⊆
      QGamXT G ccube' cE' RX cGam' RW n cP' γ' β q r :=
  fun _ hΦ ↦ QGamXT_mono_γ hγ q r
    ⟨qGam'_subset_of_le G hc hE hΓ hP RX RW n q r hΦ.1, QvT_mono G hc γ β q r hΦ.2⟩

end Mono

/-! ### The families of a step -/

section Step

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {n mw : ℕ}
  {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}
  {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
  {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)]
  {hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD} {RW : ℕ}
  {Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))}
  {𝔔 𝔔' : DomFamily (S := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) (N := N)} {B δ : ℝ}
  {I : Type} {ω : I → RWalk hD RW} {b : I → ℝ}
  {K : I → Quad (walkSeq S n mw hmw hC) N →
    (LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ)}

/-- A family from data to data on `S`, on smaller local domains. -/
theorem isDataFamilyOn_of_subset (hsub : ∀ q r Φ, Φ ∈ 𝔔' q r → Φ ∈ 𝔔 q r)
    (hK : IsWalkFamily G (dataKind (walkSeq S n mw hmw hC)) (dataKind (walkSeq S n mw hmw hC)) 𝔔
      B 0 δ ω b K)
    (hlie : ∀ ι Φ, PresLie G (K ι Φ))
    (hres : ∀ ι Φ, (restrS S n Sb).comp (K ι Φ) = K ι Φ ∧ (K ι Φ).comp (restrS S n Sb) = K ι Φ) :
    IsDataFamilyOn hG Sb 𝔔' B δ (⟨I, ω, b, K⟩ : DataFamily hD RW N) where
  isFamily := hK.mono_dom hsub
  mapsToOn := fun ι Φ _ μ hμ ↦ mem_lieCData.2 (hlie ι Φ μ (mem_lieCData.1 hμ))
  isCompressedBy := hres

/-- **The restriction `1_S𝒦_ι1_S` of a family** is a family from data to data on `S`. -/
theorem isDataFamilyOn_restr {B' : ℝ} (hB : B ≤ B') (hsub : ∀ q r Φ, Φ ∈ 𝔔' q r → Φ ∈ 𝔔 q r)
    (hK : IsWalkFamily G (dataKind (walkSeq S n mw hmw hC)) (dataKind (walkSeq S n mw hmw hC)) 𝔔
      B 0 δ ω b K)
    (hlie : ∀ ι Φ, PresLie G (K ι Φ)) :
    IsDataFamilyOn hG Sb 𝔔' B' δ (⟨I, ω, b, fun ι Φ ↦ (restrBonds (ulpS S mw hmw hC Sb)).comp
      ((K ι Φ).comp (restrBonds (ulpS S mw hmw hC Sb)))⟩ : DataFamily hD RW N) := by
  have h2 : ∀ f, restrBonds (N := N) (ulpS S mw hmw hC Sb) (restrBonds (ulpS S mw hmw hC Sb) f) =
      restrBonds (ulpS S mw hmw hC Sb) f := fun f ↦
    congrArg (fun T ↦ T f) (restr_idem (N := N) (ulpS S mw hmw hC Sb))
  have h3 : restrS (N := N) S n Sb = restrBonds (ulpS S mw hmw hC Sb) := restrS_eq S n Sb
  refine isDataFamilyOn_of_subset hsub ((isWalkFamily_restr _ hK).mono_const hB)
    (fun ι Φ ↦ presLie_comp (presLie_restr hG _) (presLie_comp (hlie ι Φ) (presLie_restr hG _)))
    fun ι Φ ↦ ?_
  rw [h3]
  exact ⟨ContinuousLinearMap.ext fun f ↦ h2 _, ContinuousLinearMap.ext fun f ↦
    congrArg (fun g ↦ restrBonds (ulpS S mw hmw hC Sb) (K ι Φ g)) (h2 f)⟩

omit [NeZero N] in
/-- The two forms of `lem:second-entry`(i). -/
theorem isPairFunction_of_seProper (h : SEProper 𝔔 (VOk G) ω K) :
    (⟨I, ω, b, K⟩ : DataFamily hD RW N).IsPairFunction G 𝔔 := fun ι Φ Φ' hO hO' hΦ hΦ' hs ↦
  (h ι Φ Φ' hO hO' hΦ hΦ' hs.1.symm fun μ x hx ↦
    (hs.2 μ x fun ν hν ↦ ⟨(hx ν hν).1.swap, (hx ν hν).2.swap⟩).symm).symm

omit [NeZero N] in
/-- The property (i) of `lem:second-entry` on smaller local domains. -/
theorem seProper_of_subset (hsub : ∀ q r Φ, Φ ∈ 𝔔' q r → Φ ∈ 𝔔 q r) (h : SEProper 𝔔 (VOk G) ω K) :
    SEProper 𝔔' (VOk G) ω K := fun ι Φ Φ' hO hO' hΦ hΦ' hU hJ ↦
  h ι Φ Φ' hO hO' (hΦ.of_sub hsub) (hΦ'.of_sub hsub) hU hJ

/-- The restriction `1_S𝒦_ι1_S` keeps the property (i) of `lem:second-entry`. -/
theorem seProper_restr (h : SEProper 𝔔 (VOk G) ω K) (R : Set (LBond (walkSeq S n mw hmw hC))) :
    SEProper 𝔔 (VOk G) ω fun ι Φ ↦ (restrBonds R).comp ((K ι Φ).comp (restrBonds R)) :=
  fun ι Φ Φ' hO hO' hΦ hΦ' hU hJ ↦
    congrArg (fun T ↦ (restrBonds R).comp (T.comp (restrBonds R))) (h ι Φ Φ' hO hO' hΦ hΦ' hU hJ)

/-- The restriction `1_S𝒦_ι1_S` of an expansion of `X = 1_SX1_S` is an expansion of `X`. -/
theorem isWalkExpansion_restr {Φ : Quad (walkSeq S n mw hmw hC) N}
    {X : (LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ)} (h : IsWalkExpansion K Φ X)
    {R : Set (LBond (walkSeq S n mw hmw hC))} (hX : X = (restrBonds R).comp (X.comp (restrBonds R))) :
    IsWalkExpansion (fun ι Φ ↦ (restrBonds R).comp ((K ι Φ).comp (restrBonds R))) Φ X := fun f ↦ by
  rw [show X f = restrBonds R (X (restrBonds R f)) from congrArg (fun T ↦ T f) hX]
  exact (restrBonds (N := N) R).hasSum (h (restrBonds R f))

variable {rM : ℝ} {F : ActNums} {hj : n + 1 ≤ S.k} {γ CI : ℝ}

/-- **The bound `‖Γ_S(𝐔, 𝐉) - Γ_S(𝐔, 0)‖₂ ≤ ½`** (Core, `lem:unit-second-entry`(ii)), by the test of Schur
(`coef_image_le`), if the constant of the family of the difference is small. -/
theorem dataNorm₂_second_le {CD : ℝ} {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ CD) (hSb : Sb ⊆ bStarO S n)
    (hsm : √N * (countND F.RW * CD * F.cS) ≤ 1 / 2) {Φ : Quad (walkSeq S n mw hmw hC) N}
    (hΦ : stGood (G := G) A.hD F.RW
      (F.dom G γ (T := walkSeq S n mw hmw hC) n (hM := A.hM) (hR := A.hR)) F.aw Φ)
    {σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n} (hσ : stσ Φ σ)
    (μ : LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ) :
    dataNorm₂ ((GammaS hG S n ΩD Φ.U Φ.J σ Sb - GammaS hG S n ΩD Φ.U 0 σ Sb) μ) ≤
      1 / 2 * dataNorm₂ μ := by
  classical
  obtain ⟨P, -⟩ := A.fam Sb hSb
  obtain ⟨b, hb⟩ := P.famD
  have hexp := P.expD Φ hΦ σ hσ
  have hres := restr_of_exp (hmw := hmw) (hC := hC) (Sb := Sb) hexp fun ι ↦ P.restrD ι Φ
  obtain ⟨D, hDdef⟩ : ∃ D : (LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ), D = GammaS hG S n ΩD Φ.U Φ.J σ Sb - GammaS hG S n ΩD Φ.U 0 σ Sb :=
    ⟨_, rfl⟩
  rw [← hDdef] at hexp hres
  obtain ⟨R, hRdef⟩ : ∃ R, R = ulpS S mw hmw hC Sb := ⟨_, rfl⟩
  rw [← hRdef] at hres
  have hRn : ∀ c ∈ R, c.1.1 = n := fun c hc ↦ ActStep.layer_ulpS (hRdef ▸ hc)
  have hpw : ∀ ι y y', ‖(1 : ℂ)‖ ≤ Real.exp (16 * 0) * Real.exp (F.δI / 2 *
      ((stFU hG A.hD F.hme A.heM F.RW F.RX F.hRW F.hRXW F.γbU Sb).ω ι).dist y y') := fun ι y y' ↦ by
    rw [norm_one, mul_zero, Real.exp_zero, one_mul]
    exact Real.one_le_exp (mul_nonneg (half_pos F.δI_pos).le (RWalk.dist_nonneg _ y y'))
  have hadm : ∀ ι, (1 : ℂ) ≠ 0 → WalkFamilies.Admissible A.hD F.RW
      (F.dom G γ (T := walkSeq S n mw hmw hC) n (hM := A.hM) (hR := A.hR))
      ((stFU hG A.hD F.hme A.heM F.RW F.RX F.hRW F.hRXW F.γbU Sb).ω ι).X Φ := fun ι _ ↦
    hΦ.1.mono (Set.subset_univ _)
  have hs := coef_summable A.hsep F.δI_pos hb hpw hadm
  have hDsum : (∑' ι : (Set.univ : Set _),
      (1 : ℂ) • (stFU hG A.hD F.hme A.heM F.RW F.RX F.hRW F.hRXW F.γbU Sb).K ι.1 Φ) = D := by
    rw [tsum_univ fun ι ↦ (1 : ℂ) • (stFU hG A.hD F.hme A.heM F.RW F.RX F.hRW F.hRXW F.γbU Sb).K ι Φ]
    ext1 f
    refine (hs.hasSum.mapL (ContinuousLinearMap.apply ℂ _ f)).unique ?_
    simp only [one_smul]
    exact hexp f
  have key := coef_image_le A.hsep A.CD_nonneg F.δI_pos A.r1' hb (cf := fun _ ↦ 1) hpw hadm Set.univ
    (E := 0) R R hRn hRn (fun c _ c' _ ι _ _ ↦ by rw [mul_zero]; exact RWalk.dist_nonneg _ _ _)
    (restrBonds R μ) fun c hc ↦ by rw [restr_apply, ite_eq_right hc]
  rw [hDsum, (hres μ).1, ← sum_hs2_filter R (D μ) fun c hc ↦ by
    rw [← (hres μ).2, restr_apply, ite_eq_right hc]] at key
  have hcnt : 0 ≤ countND F.RW := by unfold countND; positivity
  have hc1 : 0 < ((walkSeq S n mw hmw hC).toContSeq).c1 (1 / 2) (F.δI / 2) :=
    c1_pos _ (by norm_num) (half_pos F.δI_pos)
  have h1 : √N * (countND F.RW * CD * Real.exp (16 * 0) * Real.exp (-(F.δI / 2 * 0)) *
      (4 * ((walkSeq S n mw hmw hC).toContSeq).c1 (1 / 2) (F.δI / 2))) ≤ 1 / 2 := by
    rw [mul_zero, mul_zero, neg_zero, Real.exp_zero, mul_one, mul_one]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left A.c1' (mul_nonneg hcnt A.CD_nonneg))
      (Real.sqrt_nonneg _)).trans hsm
  have h0 : 0 ≤ √N * (countND F.RW * CD * Real.exp (16 * 0) * Real.exp (-(F.δI / 2 * 0)) *
      (4 * ((walkSeq S n mw hmw hC).toContSeq).c1 (1 / 2) (F.δI / 2))) := by
    have := A.CD_nonneg
    positivity
  have h2 := pow_le_pow_left₀ h0 h1 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)] at h2
  have h3 : ∑ c, hs2 (restrBonds R μ c) ≤ ∑ c, hs2 (μ c) := Finset.sum_le_sum fun c _ ↦ by
    rw [restr_apply]
    split_ifs
    · exact le_rfl
    · rw [show hs2 (0 : Matrix (Fin N) (Fin N) ℂ) = 0 by simp [hs2, ntr]]
      exact hs2_nonneg _
  have h4 := key.trans (mul_le_mul h2 h3 (Finset.sum_nonneg fun c _ ↦ hs2_nonneg _) (by norm_num))
  rw [← hDdef]
  unfold dataNorm₂
  refine (Real.sqrt_le_sqrt h4).trans (le_of_eq ?_)
  rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

/-- **The walk families of one step** from the families of `ActStep`, for all numbers `d` of the local
domains below those of `ActStep`, with the existence of the coordinate settings and the bound of the second
part of the form. -/
theorem stepWalks_of_actStep {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)] (A : ActStep hG rM F hj hmw hC ΩD γ (CI * γ)) (hγr : 0 < F.γr)
    (hRX : 32 * S.L ≤ F.RX + 9) (h₁ : F.cGam' ≤ F.cGam) (h₂ : F.cGam ≤ F.cE) (h₃ : F.cE ≤ F.ccube)
    (hsm : √N * (countND F.RW * (CI * γ) * F.cS) ≤ 1 / 2)
    {d : WalkNumbers} (hd : d.IsSmall F.cGam' F.aw) :
    ∀ RW RX, RW = F.RW → RX = F.RX →
    (∃ W : StepWalks A.hD RW N (Fin 4 × Site (nn (hS S) S.mT S.k n)),
      W.IsStepWalks hG RX (QGam G d.ccube d.cE RX d.cGam)
        (QGamXT G d.ccube d.cE RX d.cGam RW n d.cGam' γ F.β) d.aw rM F.γr γ
        { CU := F.CU, δU := F.δU, CI := CI, δI := F.δI, Cinv := max (2 * F.CinvU) 0, Csqrt := F.CT,
          Clog := F.CL }) ∧
    (∀ U, IsWalkQuad G A.hD RW (QGam G d.ccube d.cE RX d.cGam) d.aw ⟨U, 0, 0, 0⟩ →
      ∃ σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n, IsStepCoord S n rM U σ) ∧
    ∀ Sb ⊆ bStarO S n, ∀ Φ,
      IsWalkQuad G A.hD RW (QGamXT G d.ccube d.cE RX d.cGam RW n d.cGam' γ F.β) d.aw Φ →
      ∀ σ, IsStepCoord S n rM Φ.U σ → ∀ μ : LBond (oldSeq S n) → Matrix (Fin N) (Fin N) ℂ,
        dataNorm₂ ((GammaS hG S n ΩD Φ.U Φ.J σ Sb - GammaS hG S n ΩD Φ.U 0 σ Sb) μ) ≤
          1 / 2 * dataNorm₂ μ := by
  rintro _ _ rfl rfl
  have hd₁ := hd.ccube_le
  have hd₂ := hd.cE_le.trans hd₁
  have hd₃ := hd.cGam_le.trans hd₂
  have hsub₀ : ∀ q r Φ, Φ ∈ QGam (hM := A.hM) (hR := A.hR) (N := N) G d.ccube d.cE F.RX d.cGam q r →
      Φ ∈ QGam (hM := A.hM) (hR := A.hR) (N := N) G F.ccube F.cE F.RX F.cGam q r := fun q r Φ h ↦
    qGam_subset (hd₁.trans (h₁.trans (h₂.trans h₃))) (hd₂.trans (h₁.trans h₂)) (hd₃.trans h₁) F.RX q r h
  have hsub : ∀ q r Φ,
      Φ ∈ QGamXT (hM := A.hM) (hR := A.hR) (N := N) G d.ccube d.cE F.RX d.cGam F.RW n d.cGam' γ F.β q r →
      Φ ∈ F.dom G γ (T := walkSeq S n mw hmw hC) n (hM := A.hM) (hR := A.hR) q r := fun q r Φ h ↦
    qGamXT_subset_of_le G (hd₁.trans (h₁.trans (h₂.trans h₃))) (hd₂.trans (h₁.trans h₂))
      (hd₃.trans h₁) (hd.cGam'_le.trans hd₃) le_rfl F.RX F.RW n F.β q r h
  have hgood : ∀ Φ, IsWalkQuad G A.hD F.RW
      (QGamXT G d.ccube d.cE F.RX d.cGam F.RW n d.cGam' γ F.β) d.aw Φ →
      stGood (G := G) A.hD F.RW (F.dom G γ (T := walkSeq S n mw hmw hC) n (hM := A.hM) (hR := A.hR)) F.aw Φ :=
    fun Φ h ↦ ⟨h.1.of_sub hsub, walkConfig_mono hd.aw_le h.2.1, h.2.2.1, h.2.2.2⟩
  refine ⟨?_, fun U hU ↦ ((A.fam ∅ (Set.empty_subset _)).1.expF₀ ⟨U, 0, 0, 0⟩ (hU.1.of_sub hsub₀)
    (walkConfig_mono hd.aw_le hU.2.1)).1, fun Sb hSb Φ hΦ σ hσ μ ↦
      dataNorm₂_second_le A hSb hsm (hgood Φ hΦ) hσ μ⟩
  have key : ∀ Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n)),
      ∃ (F₀ F₁ : DataFamily A.hD F.RW N) (F₂ : DataParamFamily A.hD F.RW N) (F₃ F₄ : DataFamily A.hD F.RW N),
      Sb ⊆ bStarO S n →
        IsUnitFormWalks hG Sb F.RX (QGam G d.ccube d.cE F.RX d.cGam) d.aw rM F.CU F.δU F₀ ∧
        IsSecondEntryWalks hG Sb (QGamXT G d.ccube d.cE F.RX d.cGam F.RW n d.cGam' γ F.β) d.aw rM
          (CI * γ) F.δI F₁ ∧
        IsResolventWalks hG Sb (QGamXT G d.ccube d.cE F.RX d.cGam F.RW n d.cGam' γ F.β) d.aw rM F.γr
          (max (2 * F.CinvU) 0) F.δI F₂ ∧
        IsInvSqrtWalks hG Sb (QGamXT G d.ccube d.cE F.RX d.cGam F.RW n d.cGam' γ F.β) d.aw rM F.CT
          (F.δI / 8) F₃ ∧
        IsLogWalks hG Sb (QGamXT G d.ccube d.cE F.RX d.cGam F.RW n d.cGam' γ F.β) d.aw rM F.γr F.CL
          (F.δI / 8) F₄ := by
    intro Sb
    by_cases hSb : Sb ⊆ bStarO S n
    swap
    · let W₀ : StepWalks A.hD F.RW N Unit := (instInhabitedStepWalks A.hD F.RW N Unit).default
      exact ⟨W₀.form ∅, W₀.form ∅, W₀.resolvent ∅, W₀.form ∅, W₀.form ∅, fun h ↦ (hSb h).elim⟩
    obtain ⟨P, Q⟩ := A.fam Sb hSb
    obtain ⟨b₀, hb₀⟩ := P.famF₀
    obtain ⟨b₁, hb₁⟩ := P.famD
    obtain ⟨b₂, hb₂⟩ := P.famK
    obtain ⟨b₃, hb₃⟩ := Q.famT
    obtain ⟨b₄, hb₄⟩ := Q.famL
    have H₀ := isDataFamilyOn_of_subset (hG := hG) hsub₀ hb₀ P.lieF P.restrF
    have H₁ := isDataFamilyOn_of_subset (hG := hG) hsub hb₁ P.lieD P.restrD
    have H₂ := fun x hx ↦ isDataFamilyOn_restr (hG := hG) (Sb := Sb) (le_max_left (2 * F.CinvU) 0) hsub
      (hb₂ x hx) (P.lieK x hx)
    have E₂ := fun x ↦ isPairFunction_of_seProper (b := b₂) (seProper_of_subset hsub (seProper_restr
      (seProper_stK₁ A.hD F.hme A.heM F.RW F.RX F.hRW F.hRXW hRX hG _ Sb F.ccube F.cE F.cGam F.cGam'U
        F.γbF F.γbU x) (ulpS S mw hmw hC Sb)))
    have H₃ := isDataFamilyOn_of_subset (hG := hG) hsub hb₃ Q.lieT Q.restrT
    have H₄ := isDataFamilyOn_of_subset (hG := hG) hsub hb₄ Q.lieL Q.restrL
    have E₁ := isPairFunction_of_seProper (b := b₁) (seProper_of_subset hsub
      (seProper_stFU A.hD F.hme A.heM F.RW F.RX F.hRW F.hRXW hRX hG _ Sb F.γbU))
    have E₃ := isPairFunction_of_seProper (b := b₃) (seProper_of_subset hsub
      (seProper_stKT A.hD F.hme A.heM F.RW F.RX F.hRW F.hRXW hRX hG _ Sb F.ccube F.cE F.cGam F.cGam'U
        F.γbF F.γbU F.γr))
    have E₄ := isPairFunction_of_seProper (b := b₄) (seProper_of_subset hsub
      (seProper_stKL A.hD F.hme A.heM F.RW F.RX F.hRW F.hRXW hRX hG _ Sb F.ccube F.cE F.cGam F.cGam'U
        F.γbF F.γbU F.γr))
    refine ⟨_, _, ⟨_, _, fun _ ↦ b₂, fun x ι Φ ↦ (restrBonds (ulpS S mw hmw hC Sb)).comp
      ((stK₁ hG A.hD F.hme A.heM F.RW F.RX F.hRW F.hRXW F.ccube F.cE F.cGam F.cGam'U F.γbF F.γbU Sb x
        ι Φ).comp (restrBonds (ulpS S mw hmw hC Sb)))⟩, _, _, fun _ ↦
      ⟨⟨H₀, fun ι Φ Φ' h ↦ (uonly_stKF A.hD F.hme A.heM F.RW F.RX F.hRW F.hRXW hG Sb F.γbF ι Φ Φ'
          h.symm).symm, P.radF, fun U hU σ hσ ↦ (P.expF₀ ⟨U, 0, 0, 0⟩ (hU.1.of_sub hsub₀)
            (walkConfig_mono hd.aw_le hU.2.1)).2 σ hσ, fun ι Φ hΦ c c' Z _ ↦ ?_⟩,
        ⟨H₁, E₁, fun Φ hΦ σ hσ ↦ P.expD Φ (hgood Φ hΦ) σ hσ⟩,
        ⟨H₂, fun x _ ↦ E₂ x, fun ι Φ ↦ contOn_sandwich _ _ (P.contK ι Φ), fun x hx Φ hΦ σ hσ ↦ ?_⟩,
        ⟨H₃, E₃, fun Φ hΦ σ hσ hpos ↦ ?_⟩, ⟨H₄, E₄, fun Φ hΦ σ hσ hpos ↦ ?_⟩⟩⟩
    · have h := entry_le_of_family (L_le_RM A.hR) hb₀ ι Φ (hΦ.of_sub hsub₀) c c' Z
      rw [zpow_zero, mul_one] at h
      exact h
    · obtain ⟨Inv, h1, h2, h3⟩ := P.expK x hx Φ (hgood Φ hΦ) σ hσ
      refine ⟨Inv, isInverseOn_iff.2 ⟨h1, fun μ hμ ↦ ?_⟩, isWalkExpansion_restr h3 ?_⟩
      · obtain ⟨h4, h5, h6⟩ := h2 μ (mem_lieCData.1 hμ)
        exact ⟨mem_lieCData.2 h4, h5, h6⟩
      · have h4 : restrS (N := N) S n Sb = restrBonds (ulpS S mw hmw hC Sb) := restrS_eq S n Sb
        rw [← h4]
        exact h1
    · obtain ⟨h1, h2, h3⟩ := real_of_isSymmPosDefOn hG hpos
      obtain ⟨X, h4, h5, h6⟩ := Q.expT Φ (hgood Φ hΦ) σ hσ h1 h2 h3
      exact ⟨X, isInvSqrtOn_restrS hG h4 fun μ hμ ↦
        ⟨(h6 μ hμ).1, (h6 μ hμ).2.1, (h6 μ hμ).2.2.2.1, (h6 μ hμ).2.2.2.2⟩, h5⟩
    · obtain ⟨h1, h2, h3⟩ := real_of_isSymmPosDefOn hG hpos
      obtain ⟨X, h4, h5, -, h7⟩ := Q.expL Φ (hgood Φ hΦ) σ hσ h1 h2 h3
      exact ⟨X, isLogOn_restrS hG hγr hpos h4 h7, h5⟩
  choose F₀ F₁ F₂ F₃ F₄ h using key
  exact ⟨⟨F₀, F₁, F₂, F₃, F₄⟩, fun Sb hSb ↦ (h Sb hSb).1, fun Sb hSb ↦ (h Sb hSb).2.1,
    fun Sb hSb ↦ (h Sb hSb).2.2.1, fun Sb hSb ↦ (h Sb hSb).2.2.2.1, fun Sb hSb ↦ (h Sb hSb).2.2.2.2⟩

end Step

/-! ### The walk families of all steps -/

/-- **The walk families of all steps** (Core, `lem:unit-form-walks`(i), `lem:unit-second-entry`(ii),
(iii), `lem:square-root-walks`, `lem:logarithm-walks`, `thm:unit-lattice`(v)), with the quantifiers of the
module documentation.  At every step as in the Core with `10 M a_k < ℓ_𝕋` (a condition of upstream's
families, not of the Core) and for all numbers `d` of the local domains below the thresholds:
* there are families with the properties `StepWalks.IsStepWalks`, with `R_X = 50L` and `R_W = 200L`;
* at every quadruple admissible for `𝔔_Γ` whose configuration is as in `thm:walks` there is a coordinate
  setting of the step;
* at every quadruple admissible for `𝔔_{ΓX}` whose configuration is as in `thm:walks`,
  `‖Γ_S(𝐔, 𝐉) - Γ_S(𝐔, 0)‖₂ ≤ ½`. -/
theorem exists_isStepWalks {N : ℕ} [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (R₀ : SeqDom) (h28 : 28 ≤ R₀.L) :
    ∃ rMax : ℝ, 0 < rMax ∧ ∀ β : ℝ, 0 < β → β < 1 → ∀ rM : ℝ, 0 < rM → rM ≤ rMax →
    ∃ (c a γr CU δU δI Cinv Csqrt Clog : ℝ) (mw₀ : ℕ), 0 < c ∧ c ≤ 1 / 48 ∧ 0 < a ∧ 1 ≤ γr ∧ 0 ≤ CU ∧
      0 < δI ∧ δI ≤ δU / 2 ∧ 0 ≤ Cinv ∧ 0 ≤ Csqrt ∧ 0 ≤ Clog ∧
    ∀ mw, mw₀ ≤ mw → ∃ CI γU ϱ : ℝ, 0 ≤ CI ∧ 0 < γU ∧
    ∀ d : WalkNumbers, d.IsSmall c a → ∀ γ : ℝ, 0 < γ → γ ≤ γU →
    ∀ (S : SeqDom) (n : ℕ) (Rw : ℕ), IsWalkStep R₀.L mw ϱ Rw S n → 10 * R₀.L ^ S.mM < R₀.L ^ S.mT →
    ∀ (hmw : mw ≤ (oldSeq S n).mM) (hC : RetainedBaseCells (oldSeq S n) mw) hM hR
      {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)]
      (hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD),
      (∃ W : StepWalks hD (200 * S.L) N (Fin 4 × Site (nn (hS S) S.mT S.k n)),
        W.IsStepWalks hG (50 * S.L) (d.qGam G hM hR) (d.qGamX G hM hR n γ β) d.aw rM γr γ
          { CU := CU, δU := δU, CI := CI, δI := δI, Cinv := Cinv, Csqrt := Csqrt, Clog := Clog }) ∧
      (∀ U, IsWalkQuad G hD (200 * S.L) (d.qGam G hM hR) d.aw ⟨U, 0, 0, 0⟩ →
        ∃ σ : CoordSetting G (r0 (hS S) rM) (hS S) S.mT S.k n, IsStepCoord S n rM U σ) ∧
      ∀ Sb ⊆ bStarO S n, ∀ Φ, IsWalkQuad G hD (200 * S.L) (d.qGamX G hM hR n γ β) d.aw Φ →
        ∀ σ, IsStepCoord S n rM Φ.U σ → ∀ μ : LBond (oldSeq S n) → Matrix (Fin N) (Fin N) ℂ,
          dataNorm₂ ((GammaS hG S n ΩD Φ.U Φ.J σ Sb - GammaS hG S n ΩD Φ.U 0 σ Sb) μ) ≤
            1 / 2 * dataNorm₂ μ := by
  obtain ⟨rMax, hrMax, H⟩ := exists_actStep_rate hG hGc hconn R₀ h28
  refine ⟨rMax, hrMax, fun β hβ₀ hβ₁ rM hrM hrM' ↦ ?_⟩
  obtain ⟨F, mw₀, hRW, hRX, hβ, hc, h₁, h₂, h₃, hcc, haw, hγr, -, H⟩ := H β hβ₀ hβ₁ rM hrM hrM' 1 one_pos
  subst hβ
  have hγr₀ : 0 < F.γr := zero_lt_one.trans_le hγr
  refine ⟨F.cGam', F.aw, F.γr, F.CU, F.δU, F.δI, max (2 * F.CinvU) 0, F.CT, F.CL, mw₀, hc,
    (h₁.trans (h₂.trans (h₃.trans hcc))).trans (by norm_num), haw, hγr, F.CU_nonneg, F.δI_pos, F.δI_le,
    le_max_right _ _, F.CT_nonneg, F.CL_nonneg, fun mw hmw₀ ↦ ?_⟩
  obtain ⟨γU, M₀, CI, hγU, hCI, H⟩ := H mw hmw₀
  obtain ⟨X, hX⟩ : ∃ X, X = √N * (countND F.RW * F.cS) * CI := ⟨_, rfl⟩
  have hX0 : 0 ≤ X := by
    have h4 : 0 ≤ countND F.RW := by unfold countND; positivity
    have h5 := F.cS_nonneg
    rw [hX]; positivity
  refine ⟨CI, min γU (1 / (2 * (X + 1))), M₀, hCI, lt_min hγU (by positivity),
    fun d hd γ hγ hγ' S n _ hs hT hmw hC hM hR ΩD _ hD ↦ ?_⟩
  have hL : S.L = R₀.L := hs.L_eq
  have A : ActStep hG rM F hs.lt_k hmw hC ΩD γ (CI * γ) := H γ hγ (hγ'.trans (min_le_left _ _)) S n hL
    hs.lt_k (by rw [hL]; exact hT) hs.le_R hs.Ω_eq_empty
    (by have h := hs.le_blockSize; rw [← hL] at h; exact_mod_cast h) hmw hC ΩD fun _ _ ↦ hD
  have hRW' : 200 * S.L = F.RW := by rw [hRW, hL]
  have hRX' : 50 * S.L = F.RX := by rw [hRX, hL]
  have hsm : √N * (countND F.RW * (CI * γ) * F.cS) ≤ 1 / 2 := by
    have h4 := mul_le_mul_of_nonneg_left (hγ'.trans (min_le_right _ _)) hX0
    have h5 : X * (1 / (2 * (X + 1))) ≤ 1 / 2 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith only
    calc √N * (countND F.RW * (CI * γ) * F.cS) = X * γ := by rw [hX]; ring
      _ ≤ 1 / 2 := h4.trans h5
  exact stepWalks_of_actStep A hγr₀ (by omega) h₁ h₂ h₃ hsm hd _ _ hRW' hRX'


end CoreLean.WilsonLoop
