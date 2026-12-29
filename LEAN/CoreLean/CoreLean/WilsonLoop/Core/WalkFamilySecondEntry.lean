module

public import CoreLean.LASELocal
public import CoreLean.P3V2b
public import CoreLean.SecondEntry23
public import CoreLean.WilsonLoop.Core.StepWalksUpstream
public import CoreLean.WilsonLoop.Core.WalkTermFamilyReal
public import CoreLean.WilsonLoop.Lattice.PlaqIn
public import CoreLean.SecondEntry20
public import CoreLean.SecondEntry22
public import CoreLean.StepActSecond

/-!
# The second entry of a walk family

## Main statements

* `vOk_iff` identifies the torus representatives of `Quad.IsCore` with upstream's `VOk`.
* `WalkTermFamily.isPairFunction_iff_seProper` identifies the bundled property of
  `lem:second-entry`(i) with upstream's `GridMaps.SEProper` on `VOk G`.
* `WalkTermFamily.IsPairFunction.eq_of_local` only needs agreement of the configurations on
  the bonds of the walk, as in the Core.
* `WalkTermFamily.IsFamily.realVersion_data` specialises `WalkTermFamily.IsFamily.realVersion`
  to data-valued families. `WalkTermFamily.IsPairFunction.realVersion` gives operation (6)
  in the proof of `lem:second-entry`.
* `isPairFunction_useAtResolvent` applies upstream's results to `lem:unit-second-entry`(iii), for
  the zero-current inverse on any larger local domains; `isPairFunction_uipKR` supplies that
  inverse. For the difference family of (ii) see upstream's `WalkFamilies.seProper_stFU`.
* `IsUnitFormWalks.realVersion_union` gives the family and second-entry properties for the
  real version used in `def:fluctuation-activities`(iii).

## Implementation notes

Upstream compares the primed term to the unprimed one and uses the plaquettes with the
opposite orientation. It also allows a predicate `Ok` on the quadruples. In particular,
`VOk G` requires a configuration in the complexified group and an antisymmetric two-form on
the whole torus. These conditions are separate from admissibility on the region of a walk.

## References

Core, `def:configurations`, `eq:same-second-entry`, `lem:second-entry`, `lem:real-walk-families`,
`lem:unit-inverse-walks`, `lem:unit-second-entry`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkFamilies GridMaps

variable {N : ℕ} {T : SeqDom} {hM : 12 ≤ T.L ^ T.mM} {hR : 12 * T.L ≤ T.R} {RW : ℕ}
  {𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)}

/-- Upstream's `VOk` imposes the configuration and two-form conditions of
`def:configurations` on torus representatives. -/
theorem vOk_iff {G : GaugeGroup N} {Φ : Quad T N} : VOk G Φ ↔ Φ.IsCore G := Iff.rfl

/-- The two conventions for `eq:same-second-entry` agree. The plaquettes in `JAgree` are
`p_{νμ}` where `SameSecondEntryOn` uses `p_{μν}`, with the same four corners. -/
theorem sameSecondEntryOn_iff {Φ Φ' : Quad T N} {X : Set (Site (SequenceAverages.N0 T))} :
    SameSecondEntryOn Φ Φ' X ↔ Φ.U = Φ'.U ∧ JAgree X Φ' Φ := by
  simp only [SameSecondEntryOn, JAgree, SupportCont.Six, LatticePaths.plaqIn_comm]

namespace WalkTermFamily

variable {ΩD : Set (Tor (ellT T.L T.mT))} {hD : GridDirichlet T hM hR ΩD}
  {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] {F : WalkTermFamily hD RW N E₁ E₂}

variable {κ₁ : ObjKind (N := N) (S := T) E₁} (c₁ : κ₁.ConjStr) in
/-- **Real versions of families with values in data** (Core, `lem:real-walk-families`(ii),
`def:unit-walks`(iii)). The block norms and the linear action of the data kind give all the
output hypotheses of `IsFamily.realVersion`. -/
theorem IsFamily.realVersion_data [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    {F : WalkTermFamily hD RW N E₁ (LBond T → Matrix (Fin N) (Fin N) ℂ)}
    {𝔔 : DomFamily (S := T) (hM := hM) (hR := hR) (N := N)} {B : ℝ} {p : ℤ} {δ : ℝ}
    (h𝔔 : ConjInvariant 𝔔) (h : F.IsFamily G κ₁ (dataKind T) 𝔔 B p δ) :
    (F.realVersion c₁ (dataKindConjStr hG T)).IsFamily G κ₁ (dataKind T) 𝔔 B p δ := by
  have hn := dataKind_isBlockNorm (N := N) T
    ((show T.L ≤ T.R by omega).trans (Nat.le_mul_of_pos_right _ (by omega)))
  have hs : (dataKind (N := N) T).IsSeminormKind := dataKind_isSeminormKind
  exact h.realVersion c₁ _ hG h𝔔 (hn.isBlockSeminorm_of_isSeminormKind hs) hs.isLinearAction

variable {G : GaugeGroup N}

/-- **`lem:second-entry`(i)** gives properness on the quadruples of the Core. -/
theorem IsPairFunction.seProper (h : F.IsPairFunction G 𝔔) :
    SEProper 𝔔 (VOk G) F.walk F.term :=
  fun ι Φ Φ' ho ho' hΦ hΦ' hU hJ ↦
    h ι Φ' Φ (vOk_iff.mp ho') (vOk_iff.mp ho) hΦ' hΦ (sameSecondEntryOn_iff.mpr ⟨hU, hJ⟩)

/-- Properness on any class containing the Core's quadruples suffices for
`lem:second-entry`(i). -/
theorem isPairFunction_of_seProper {Ok : Quad T N → Prop} (hOk : VOk G ≤ Ok)
    (h : SEProper 𝔔 Ok F.walk F.term) :
    F.IsPairFunction G 𝔔 := by
  intro ι Φ Φ' ho ho' hΦ hΦ' hsame
  obtain ⟨hU, hJ⟩ := sameSecondEntryOn_iff.mp hsame
  exact h ι Φ' Φ (hOk _ (vOk_iff.mpr ho')) (hOk _ (vOk_iff.mpr ho)) hΦ' hΦ hU hJ

/-- **`lem:second-entry`(i)** in the two APIs, with the same condition on the quadruples
and admissibility tested on the set of the individual walk. -/
theorem isPairFunction_iff_seProper :
    F.IsPairFunction G 𝔔 ↔ SEProper 𝔔 (VOk G) F.walk F.term :=
  ⟨IsPairFunction.seProper, isPairFunction_of_seProper le_rfl⟩

/-- **`lem:second-entry`(i) on the bonds of the walk**. By (W2) and locality of the domains,
the configurations need agree only there. -/
theorem IsPairFunction.eq_of_local [NeZero N]
    {κ₁ : ObjKind (N := N) (S := T) E₁} {κ₂ : ObjKind (N := N) (S := T) E₂}
    {B δ : ℝ} {p : ℤ} (h : F.IsPairFunction G 𝔔) (hF : F.IsFamily G κ₁ κ₂ 𝔔 B p δ)
    (hloc : IsLocalDomains G 𝔔) (ι : F.Idx) {Φ Φ' : Quad T N}
    (ho : VOk G Φ) (ho' : VOk G Φ')
    (hΦ : WalkFamilies.Admissible hD RW 𝔔 (F.walk ι).X Φ)
    (hΦ' : WalkFamilies.Admissible hD RW 𝔔 (F.walk ι).X Φ')
    (hU : ∀ μ x, x ∈ (F.walk ι).X → x + unit _ μ ∈ (F.walk ι).X → Φ.U μ x = Φ'.U μ x)
    (hJ : JAgree (F.walk ι).X Φ' Φ) : F.term ι Φ = F.term ι Φ' :=
  (isPairFunction_iff_seProper.mp h).of_local hF.local_quad hloc
    (fun _ _ hu hk ↦ ⟨hu.1, hk.2⟩) ι Φ' Φ ho' ho hΦ' hΦ hU hJ

/-- Taking the real version preserves `lem:second-entry`(i) on conjugation invariant domains
(operation (6) of its proof, `lem:real-walk-families`(ii)). -/
theorem IsPairFunction.realVersion {κ₁ : ObjKind (N := N) (S := T) E₁}
    {κ₂ : ObjKind (N := N) (S := T) E₂} (c₁ : κ₁.ConjStr) (c₂ : κ₂.ConjStr)
    (h𝔔 : ConjInvariant 𝔔) (h : F.IsPairFunction G 𝔔) :
    (F.realVersion c₁ c₂).IsPairFunction G 𝔔 :=
  isPairFunction_iff_seProper.mpr
    (WalkFamilies.SEProper.real (Ok := VOk G) c₁ c₂ h𝔔 (fun _ ↦ vOk_conj) h.seProper)

end WalkTermFamily

section Resolvent

variable {ΩD : Set (Tor (ellT T.L T.mT))} [Fact (T.IsWide ΩD)] {hD : GridDirichlet T hM hR ΩD}
  {Ok : Quad T N → Prop}

/-- **`lem:unit-inverse-walks`(iv)**. The restrictions on both sides of the parametrix
preserve `lem:second-entry`(i). -/
theorem seProper_uipKR [NeZero N] {G : GaugeGroup N} (hG : G.LieInput)
    {I : Type} {ω : I → RWalk hD RW}
    {K : I → Quad T N → (LBond T → Matrix (Fin N) (Fin N) ℂ) →L[ℂ]
      (LBond T → Matrix (Fin N) (Fin N) ℂ)}
    (hK : SEProper 𝔔 Ok ω K) {KΓ : ℕ} (hKW : KΓ ≤ RW + 9) (Sb : Set (LBond T)) (x : ℝ) :
    SEProper 𝔔 Ok (uipW hD ω KΓ) (uipKR hG hD 𝔔 K ω KΓ Sb x) :=
  ((seProper_uipK hG hK hKW Sb x).comp_right _).comp_left _

/-- **`lem:second-entry`(i) for the resolvent of `lem:unit-second-entry`(iii)**.
At each parameter the family in `USEBody` consists of the zero-current inverse and its
products with the nonempty chains of the negative perturbation times that inverse. -/
theorem seProper_resolvent {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {I J : Type} {ω : I → RWalk hD RW} {ω₀ : J → RWalk hD RW}
    {K : I → Quad T N → E →L[ℂ] E} {K₀ : J → Quad T N → E →L[ℂ] E}
    (h : SEProper 𝔔 Ok ω K) (h₀ : SEProper 𝔔 Ok ω₀ K₀) :
    let ωS := serW (prodW ω ω₀)
    SEProper 𝔔 Ok (Sum.elim ω₀ (prodW ω₀ ωS))
      (Sum.elim K₀ (prodK (ω := ω₀) (ω' := ωS) K₀
        (serK (ω := prodW ω ω₀) (prodK (ω := ω) (ω' := ω₀) (fun ι Φ ↦ -K ι Φ) K₀)))) :=
  h₀.sumElim (WalkFamilies.SEProper.prodK h₀
    (WalkFamilies.SEProper.serK (WalkFamilies.SEProper.prodK h.neg h₀)))

end Resolvent

section Unit

open WalkLocal RetainedUnit MultiscaleAverages

variable [NeZero N] {S : SeqDom} {n mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM}
  {hC : RetainedBaseCells (oldSeq S n) mw} {G : GaugeGroup N} (hG : G.LieInput)
  {hM : 12 ≤ (walkSeq S n mw hmw hC).L ^ (walkSeq S n mw hmw hC).mM}
  {hR : 12 * (walkSeq S n mw hmw hC).L ≤ (walkSeq S n mw hmw hC).R}
  {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)]
  {hD : GridDirichlet (walkSeq S n mw hmw hC) hM hR ΩD}
  {𝔔 : DomFamily (S := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) (N := N)}
  {e m' RX : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ (walkSeq S n mw hmw hC).mM)
  (hRW : 2 ≤ RW) (hRXW : RX ≤ RW) (hRX : 32 * (walkSeq S n mw hmw hC).L ≤ RX + 9)
  (Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))) (γb : ℝ)

omit [Fact (S.IsWide ΩD)] in
/-- **The family used for `Γ(s)`** (Core, `def:fluctuation-activities`(iii)). On `𝔔_{ΓX}`
take the real version of the union of the form and difference families. It satisfies (W1)–(W3)
at the smaller rate, and `lem:second-entry`(i). -/
theorem IsUnitFormWalks.realVersion_union {d : WalkNumbers} {aw rM CU δU B δ γ β : ℝ}
    {Sb : Set (Fin 4 × Site (nn (hS S) S.mT S.k n))} {F F' : DataFamily hD RW N}
    (h : IsUnitFormWalks hG Sb RX (d.qGam G hM hR) aw rM CU δU F)
    (h' : IsSecondEntryWalks hG Sb (d.qGamX G hM hR n γ β) aw rM B δ F') (hδ : δ ≤ δU) :
    let c := dataKindConjStr hG (walkSeq S n mw hmw hC)
    let H := (F.union F').realVersion c c
    H.IsFamily G (dataKind _) (dataKind _) (d.qGamX G hM hR n γ β) (CU + B) 0 δ ∧
      H.IsPairFunction G (d.qGamX G hM hR n γ β) := by
  have hd := (h.isDataFamilyOn_qGamX (γ := γ) (β := β) hG).mono_rate hG hδ
  exact ⟨(hd.isFamily.union h'.isFamily).realVersion_data _ hG (QGamXT_conj G),
    ((h.isPairFunction hG).union h'.isPairFunction).realVersion _ _ (QGamXT_conj G)⟩

include hRX in
/-- **The zero-current inverse in `thm:unit-lattice`(v)**. The input of `ufwK` reads only
the configuration. Thus the family `uipKR` of `lem:unit-inverse-walks`(iv) satisfies
`lem:second-entry`(i) at every parameter. -/
theorem isPairFunction_uipKR (x : ℝ) :
    let T := walkSeq S n mw hmw hC
    let ω := ufwW hD hRXW (ulvωY hD RW hRW)
    let K := ufwK hG hD hRXW γb (ulvωY hD RW hRW) (ulvKY hG hD hme heM RW hRW) Sb
    let KΓ := RW - 20 * T.L
    let K₀ := uipKR hG hD 𝔔 K ω KΓ {c : LBond T | c ∈ sBondSet S n Sb} x
    ∀ b, (⟨_, uipW hD ω KΓ, b, K₀⟩ : DataFamily hD RW N).IsPairFunction G 𝔔 := by
  intro T ω K KΓ K₀ b
  have hY : UOnly' (ulvKY hG hD hme heM RW hRW) :=
    UOnly'.of_reset fun _ _ ↦ rfl
  exact WalkTermFamily.isPairFunction_iff_seProper.mpr (seProper_uipKR hG
    (seProper_ufwK hG hRXW γb hRX (SEProper.of_U _ _ hY) Sb)
    ((Nat.sub_le _ _).trans (Nat.le_add_right _ _)) _ x)

include hRX in
/-- **The pair property of the resolvent** (`lem:unit-second-entry`(iii),
`lem:second-entry`(i)). Restrict the zero-current inverse from `𝔔'_Γ` to `𝔔_{ΓX}`
(`WalkNumbers.qGamX_subset_qGam'`) and form the family of `USEBody` at each `x`.
The constants `γbF` and `γb` of the input families may differ, as in `ULVBody`(b). -/
theorem isPairFunction_useAtResolvent
    {𝔔' : DomFamily (S := walkSeq S n mw hmw hC) (hM := hM) (hR := hR) (N := N)}
    (hsub : ∀ q r, 𝔔 q r ⊆ 𝔔' q r) (γbF x : ℝ) :
    let T := walkSeq S n mw hmw hC
    let F := useAtFams mw hmw hC hG hD hme heM RW RX hRW hRXW Sb γb
    let ω := ufwW hD hRXW (ulvωY hD RW hRW)
    let K := ufwK hG hD hRXW γbF (ulvωY hD RW hRW) (ulvKY hG hD hme heM RW hRW) Sb
    let KΓ := RW - 20 * T.L
    let ω₀ := uipW hD ω KΓ
    let K₀ := uipKR hG hD 𝔔' K ω KΓ {c : LBond T | c ∈ sBondSet S n Sb} x
    let ωS := serW (prodW F.ω ω₀)
    let Kx := Sum.elim K₀ (prodK (ω := ω₀) (ω' := ωS) K₀
      (serK (ω := prodW F.ω ω₀) (prodK (ω := F.ω) (ω' := ω₀) (fun ι Φ ↦ -F.K ι Φ) K₀)))
    ∀ b, (⟨_, Sum.elim ω₀ (prodW ω₀ ωS), b, Kx⟩ : DataFamily hD RW N).IsPairFunction G 𝔔 := by
  intro T F ω K KΓ ω₀ K₀ ωS Kx b
  have h₀ := (isPairFunction_uipKR (hD := hD) (𝔔 := 𝔔') hG hme heM hRW hRXW hRX Sb γbF x
    (fun j ↦ b (.inl j))).mono hsub
  exact WalkTermFamily.isPairFunction_iff_seProper.mpr
    (seProper_resolvent (seProper_stFU hD hme heM RW RX hRW hRXW hRX hG 𝔔 Sb γb) h₀.seProper)

end Unit

end CoreLean.WilsonLoop
