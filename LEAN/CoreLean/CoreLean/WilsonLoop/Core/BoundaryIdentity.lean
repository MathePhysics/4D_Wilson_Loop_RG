module

public import CoreLean.WilsonLoop.Core.BoundaryMembership
public import CoreLean.WilsonLoop.Core.BoundaryMoveFn
public import CoreLean.WilsonLoop.Core.BoundaryPotentials
public import CoreLean.WilsonLoop.Core.FinerGauge

/-!
# The identity for the potentials of the boundary terms

`prop:boundary-potentials`(iii) (Core, `BALABAN_CORE.tex`): the potentials have the sum of the differences of the boundary terms at
`(U_n, J(U_n))`, with the boundary fields of `U_n`, and at `(U_{n+1}, J(U_{n+1}))`, with those of `U_{n+1}`.

* `BoundaryFamily.InteriorLocal`: the term reads the second entry of a pair at the interior bonds of its support only, by the
  definition of the boundary terms of a density (`BoundaryFamily.ReadsOn.interiorLocal`).
* `boundaryMoveFn_eq_config`: at a real form `ℋ` the function `Φ_τ` is the term at the configuration `(e^{ia₀ℋ}U_{n+1})^w`,
  `w = u_ℋ`, although `Φ_τ` reads the form on the blocks which meet the support only.
* `boundaryValue_of_move`: the boundary field of `U_n` is `Ad_w𝒯_ℋ` of that of `U_{n+1}`.
* `BoundarySetting.sum_boundaryPot_eq`: the identity.

**The interior bonds.** The current of `U_n` at a bond of `X^♮` which is not interior reads the configuration outside `X^♮`, and `Φ_τ` does
not. The remark after `def:regular-terms` shows for the regular terms, whose domain is a whole space of pairs, that these values do not
enter. The domain of a boundary term is not a whole space, so that this is a condition on the term here.
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages LatticePaths RelativeAverage RegularAverages
  AxialStraightLattice RetainedGauge RetainedUnit AverageHolo PairConcrete RetainedAdmissiblePair WalkLocal
  RetainedSmallField SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)

section Term

variable {S : SeqDom} {π : CubeGrid (SequenceAverages.N0 S)} {j : ℕ} {P : Type*}

/-- **The term reads the second entry at the interior bonds** of its support only: its domain and its value do not depend on the other
values. -/
def BoundaryFamily.InteriorLocal (B : BoundaryFamily N π j P) (X : Finset π.Idx) : Prop :=
  ∀ (F : ScaleForms N (SequenceAverages.N0 S)) (p : P) (q q' : PairOn N (B.support X)) (r : Fine[S] → GLN) (h : Fin j → Forms[S]),
    q.U = q'.U → (∀ b, IsInteriorBond S (B.support X : Set Fine[S]) b.1.1 b.1.2 → q.J b = q'.J b) →
      ((q, r, h) ∈ B.domain X F p ↔ (q', r, h) ∈ B.domain X F p) ∧ B X q F p r h = B X q' F p r h

/-- An interior bond of a finite set of sites, in the notation of the pair spaces. -/
theorem isInteriorBond_of_mem {X : Finset Fine[S]} {b : Fin 4 × Fine[S]} (hb : b ∈ innerBondsIn X) :
    IsInteriorBond S (X : Set Fine[S]) b.1 b.2 :=
  ⟨mem_bondsIn.1 (innerBondsIn_subset_bondsIn X hb), fun ν hν =>
    ⟨(plaqIn_coe_iff.2 (mem_innerBondsIn.1 hb ν hν).1).swap, (plaqIn_coe_iff.2 (mem_innerBondsIn.1 hb ν hν).2).swap⟩⟩

/-- **The boundary terms of a density** have the property `InteriorLocal`: the clause on the interior bonds of `X^♮ ∩ W` in
`BoundaryFamily.ReadsOn`, an interior bond of a subset being interior in the larger set. -/
theorem BoundaryFamily.ReadsOn.interiorLocal {B : BoundaryFamily N π j P} {𝒟 : Set (Finset π.Idx)} {W : Finset Fine[S]}
    (h : B.ReadsOn 𝒟 W) {X : Finset π.Idx} (hX : X ∈ 𝒟) : B.InteriorLocal X := fun F p q q' r hf hU hJ =>
  h X hX F p r hf q q' ⟨funext fun b => congrFun hU _, fun _ hb =>
    hJ _ (isInteriorBond_of_mem (innerBondsIn_mono Finset.inter_subset_left hb))⟩

/-- **`Φ_τ` at a real form** is the term at the configuration `U_n = (e^{ia₀ℋ}𝐔)^w`, `w = u_ℋ`, with its current, at the rotation `r`
and at the boundary field `h' = Ad_w𝒯_ℋh`. The set `W` of the bonds at which `Φ_τ` reads the form contains the bonds of the blocks which
meet the support and those of the two blocks of a bond of the boundary field. -/
theorem boundaryMoveFn_eq_config {h₀ : ℕ} {c C : ℝ} (K : MoveConst G h₀ c C) (hS : MoveSeq h₀ S) (hG : G.LieInput)
    {B : BoundaryFamily N π j P} {𝒟 : Set (Finset π.Idx)} {𝔘 : (X : Finset π.Idx) → Set (PairOn N (B.support X))}
    {Ω : ℕ → Finset Fine[S]} {ρ : BoundaryRadii} {geo : BoundaryGeometry π} {Sb : ℕ → Set (Fin 4 × Fine[S])}
    {adm : Finset π.Idx → Set (Fine[S] → GLN)} (hB : B.IsBoundaryShape G 𝒟 𝔘 Ω ρ geo Sb adm) {X : Finset π.Idx} (hX : X ∈ 𝒟)
    (hint : B.InteriorLocal X) {F : ScaleForms N (SequenceAverages.N0 S)} (hF : ∀ i μ x, F i μ x ∈ G.lie) {p : P} {U₀ : Cfg[S]}
    {A D ℋ : Forms[S]} {α : ℝ} {W : Set (Fin 4 × Fine[S])} {𝔅 : Set (BPt S)} (hs : SmallMove G S c U₀ A (moveForm hG S W ℋ) α 𝔅)
    (hY : ∀ x ∈ B.support X, x ∈ blockSet S 𝔅)
    (hA : ∀ ν x, A ν x ∈ G.lie) (hD : ∀ ν x, D ν x ∈ G.lie) (hℋ : ∀ ν x, ℋ ν x ∈ G.lie)
    (hWY : ∀ μ x, x ∈ B.support X → x + unit _ μ ∈ B.support X → (μ, x) ∈ W)
    (hWb : ∀ x ∈ B.support X, ∀ p : BPt S, S.ef x ∈ S.Δy p.val → ∀ μ z, S.ef z ∈ S.Δy p.val →
      S.ef (z + unit _ μ) ∈ S.Δy p.val → (μ, z) ∈ W)
    {h h' : Fin j → Forms[S]} {r : Fine[S] → GLN} (hr : ∀ x, r x ∈ G.carrier) (hadm : r ∈ adm X)
    (hWf : ∀ (i : Fin j) μ x, (μ, x) ∈ geo.boundaryBondsIn Sb (B.support X) (i + 1) → x ∈ B.support X ∧ ∃ p₁ p₂ : BPt S,
      MoveBlocks S U₀ α 𝔅 i p₁ p₂ μ (crd S i (S.ef x)) ∧ ∀ ν z, z ∈ twoBlocks S p₁ p₂ → z + unit _ ν ∈ twoBlocks S p₁ p₂ → (ν, z) ∈ W)
    (hh' : ∀ i μ x, h' i μ x ∈ G.lie)
    (hhh : ∀ (i : Fin j) μ x, (μ, x) ∈ geo.boundaryBondsIn Sb (B.support X) (i + 1) →
      h' i μ x = Ad (pairTransformation S U₀ A ℋ x) (fieldTransport S U₀ A ℋ i μ (crd S i (S.ef x)) (h i μ x)))
    (hdom : boundaryTriple hG U₀ A D W (B.support X) (geo.boundaryBondsIn Sb (B.support X)) r h ℋ ∈ B.domain X F p)
    {Un : Cfg[S]} (hw : ∀ x, pairTransformation S U₀ A ℋ x ∈ G.carrier)
    (hUn : Un = (moveC (moveC U₀ (aC S • A)) (aC S • ℋ)).gauge (pairTransformation S U₀ A ℋ)) :
    boundaryMoveFn hG B X F p U₀ A D W (geo.boundaryBondsIn Sb (B.support X)) r h ℋ =
      B X (pairRestrict (B.support X) (Un, current (aC S) hG Un + AdF1 (pairTransformation S U₀ A ℋ) D)) F p r h' := by
  have hℋc : ∀ ν x, ℋ ν x ∈ G.lieC := fun ν x => GaugeGroup.lie_subset_lieC (hℋ ν x)
  have hcut : moveForm hG S W ℋ = cutForm W ℋ := moveForm_of_mem hℋc
  have hcl : ∀ ν x, moveForm hG S W ℋ ν x ∈ G.lie := fun ν x => by
    rw [hcut]; unfold cutForm
    split_ifs
    exacts [hℋ ν x, G.zero_mem_lie]
  have hcW : ∀ ν x, (ν, x) ∈ W → moveForm hG S W ℋ ν x = ℋ ν x := fun ν x hx => by
    rw [hcut]; unfold cutForm; exact ite_eq_left hx
  set H' := moveForm hG S W ℋ with hH'
  set w := pairTransformation S U₀ A ℋ with hwdef
  set w' := moveGauge S U₀ A H' (B.support X) with hw'def
  have hw' : ∀ x, w' x ∈ G.carrier := moveGauge_mem_carrier K hS hs hY (fun ν x _ _ => hA ν x) fun ν x _ _ => hcl ν x
  -- the two transformations agree on the support
  have hww : ∀ x ∈ B.support X, w' x = w x := fun x hx => (moveGauge_of_mem U₀ A H' hx).trans <|
    pairTransformation_local S U₀ U₀ A H' A ℋ (determiningBlockOfFine S x) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun μ z h1 h2 => hcW μ z (hWb x hx _ (mem_determiningBlockOfFine S x) μ z h1 h2)) x (mem_determiningBlockOfFine S x)
  have hexp : ∀ E : Forms[S], (∀ ν x, E ν x ∈ G.lie) → ∀ ν x, expU (Complex.I • (aC S • E) ν x) ∈ G.carrier :=
    fun E hE ν x => exp_mem_of_lie G (G.smul_mem_lie (hE ν x) (a0 S))
  have hmem : ∀ E : Forms[S], (∀ ν x, E ν x ∈ G.lie) → ∀ ν x, moveC (moveC U₀ (aC S • A)) (aC S • E) ν x ∈ G.carrier := fun E hE ν x =>
    G.carrier.mul_mem (hexp _ hE ν x) (G.carrier.mul_mem (hexp _ hA ν x) (hs.gauge ν x))
  set T := boundaryTriple hG U₀ A D W (B.support X) (geo.boundaryBondsIn Sb (B.support X)) r h ℋ with hT
  -- the boundary field in the gauge of the move
  let h'' : Fin j → Forms[S] := fun i μ x => Ad (w' x)⁻¹ (h' i μ x)
  have hbd : ∀ (i : Fin j) μ x, (μ, x) ∈ geo.boundaryBondsIn Sb (B.support X) (i + 1) → T.2.2 i μ x = h'' i μ x := by
    intro i μ x hx
    obtain ⟨hxY, p₁, p₂, hbb, hW2⟩ := hWf i μ x hx
    show moveField S U₀ A H' (geo.boundaryBondsIn Sb (B.support X)) h i μ x = Ad (w' x)⁻¹ (h' i μ x)
    have e1 : fieldTransport S U₀ A H' i μ (crd S i (S.ef x)) (h i μ x) =
        fieldTransport S U₀ A ℋ i μ (crd S i (S.ef x)) (h i μ x) :=
      fieldTransport_congr hS.mT_le hbb.toBondBlocks (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun ν z h1 h2 => hcW ν z (hW2 ν z h1 h2)) _
    unfold moveField
    rw [ite_eq_left hx, e1, hhh i μ x hx, hww x hxY, Ad_inv_Ad]
  obtain ⟨hd1, hv1⟩ := hB.boundary_local X hX F p T.1 T.2.1 T.2.2 h'' hbd
  have hd1' : (T.1, T.2.1, h'') ∈ B.domain X F p := hd1.1 hdom
  have hrot : w' * T.2.1 = r := by
    funext x
    show w' x * ((w' x)⁻¹ * r x) = r x
    rw [mul_inv_cancel_left]
  have had : adForms w' h'' = h' := by
    funext i μ x
    show Ad (w' x) (Ad (w' x)⁻¹ (h' i μ x)) = h' i μ x
    rw [Ad_Ad_inv']
  have hd2 := hB.gauge_mem X hX F p _ hd1' w' hw' (by show w' * T.2.1 ∈ adm X; rw [hrot]; exact hadm)
  have hreal : BoundaryFamily.IsRealArg G T.1 F T.2.1 h'' :=
    ⟨fun b => ⟨hmem H' hcl _ _, hG.add_mem _ (current_mem_lie hG (a0 S) (hmem H' hcl) _ _) _ (hD _ _)⟩, hF,
      fun x => G.carrier.mul_mem (G.carrier.inv_mem (hw' x)) (hr x), fun i μ x => G.Ad_mem_lie (G.carrier.inv_mem (hw' x)) (hh' i μ x)⟩
  have hv2 := hB.gauge_invariant X hX F p _ hd1' hreal w' hw' hd2
  simp only [hrot, had] at hv2
  -- the pair of `U_n`
  have hUU : ∀ ν, ∀ x ∈ bondsOf (B.support X : Set Fine[S]) ν, moveC (moveC U₀ (aC S • A)) (aC S • H') ν x =
      moveC (moveC U₀ (aC S • A)) (aC S • ℋ) ν x := fun ν x hx => by
    simp only [moveC, Pi.smul_apply, hcW ν x (hWY ν x hx.1 hx.2)]
  have hv3 := (hint F p (T.1.gauge w') (pairRestrict (B.support X) (Un, current (aC S) hG Un + AdF1 w D)) r h' (by
      funext b
      have hb1 : b.1.2 ∈ B.support X := (mem_bondsIn.1 b.2).1
      have hb2 : b.1.2 + unit _ b.1.1 ∈ B.support X := (mem_bondsIn.1 b.2).2
      show w' b.1.2 * moveC (moveC U₀ (aC S • A)) (aC S • H') b.1.1 b.1.2 * (w' (b.1.2 + unit _ b.1.1))⁻¹ = Un b.1.1 b.1.2
      rw [hUU _ _ ⟨hb1, hb2⟩, hww _ hb1, hww _ hb2, hUn]
      rfl) fun b hb => by
      have hb1 : b.1.2 ∈ B.support X := (mem_bondsIn.1 b.2).1
      show Ad (w' b.1.2) (current (aC S) hG (moveC (moveC U₀ (aC S • A)) (aC S • H')) b.1.1 b.1.2 + D b.1.1 b.1.2) =
        current (aC S) hG Un b.1.1 b.1.2 + Ad (w b.1.2) (D b.1.1 b.1.2)
      rw [current_congr_interior hG hUU hb, hww _ hb1, Ad_add, hUn, current_gauge_of_mem_carrier _ hG _ hw]
      rfl).2
  exact hv1.trans (hv2.symm.trans hv3)

/-- **The boundary field of `U_n`** (`lem:boundary-transport`(iii) in the form of the remark before `prop:boundary-potentials`): if the
transports of the step are trivial for both configurations and their localised fields have the same value `𝔳` at the bond, the boundary
field of `U_n = (e^{ia₀ℋ}𝐔)^w` at a bond with the first end `y` is `Ad_{w(y)}𝒯_ℋ` of that of `𝐔`. -/
theorem boundaryValue_of_move {U₀ Un : Cfg[S]} {A ℋ : Forms[S]} {n : ℕ} (hn : n ≤ S.k)
    (hUn : Un = (moveC (moveC U₀ (aC S • A)) (aC S • ℋ)).gauge (pairTransformation S U₀ A ℋ)) (μ : Fin 4)
    (y : Site (nn (hS S) S.mT S.k n)) {𝔳 : GLN}
    (hm : ‖((averaged S (moveC U₀ (aC S • A)) n μ y * 𝔳⁻¹ : GLN) : Mat) - 1‖ < 1) :
    boundaryValue 1 1 (averaged S Un n μ y) 𝔳 = Ad (pairTransformation S U₀ A ℋ (SFCov.ups (hS S) S.mT S.k n y))
      (fieldTransport S U₀ A ℋ n μ y (boundaryValue 1 1 (averaged S (moveC U₀ (aC S • A)) n μ y) 𝔳)) := by
  have h1 : averaged S Un n = (averaged S (moveC (moveC U₀ (aC S • A)) (aC S • ℋ)) n).gauge
      (pairTransformation S U₀ A ℋ ∘ SFCov.ups (hS S) S.mT S.k n) := by
    rw [hUn]; exact SFCov.Mpow_gauge _ _ _ _ _ n hn
  rw [h1]
  exact boundaryValue_eq_Ad_boundaryTransport _ _ _ _ 𝔳 hm

end Term

section Sum

open SequenceIndex RetainedVariational WalkFamilies WalkBridge Finset

variable {hG : G.LieInput} {S : SeqDom} {n : ℕ} {rM : ℝ} {F : WalkNums} {hj : n < S.k} {mw : ℕ}
  {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {Q : PairSetting hG S}
  {U : Config N (SequenceAverages.N0 S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
  {ΩD : Set (Tor (ellT (WalkFamilies.walkSeq S n mw hmw' hC).L (WalkFamilies.walkSeq S n mw hmw' hC).mT))} [Fact (S.IsWide ΩD)] {O : StepObjs hG rM F hj hmw' hC ΩD Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {U' : Config N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))}
  {v : Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
    Form2 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
      Form0 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC)) ×
        Form1 N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))} {g : ℝ}
  {A : Form1 N (nn (hS S) S.mT S.k n)} {V : Config N (SequenceAverages.N0 S)} {A' : Form1 N (SequenceAverages.N0 S)}
  {α Bb : ℝ} {ι : Type*} {T : Finset ι} {τ : ι → BoundaryTerm N S n hj.le} {near : ι → Prop} {w : ι → ℝ} {d₀ : ℕ}
  {Nc : Fin (n + 1) → ℝ} {κ B₀ η ts cζ : ℝ}

/-- **`prop:boundary-potentials`(iii)**: if the field at the parameters `1` is `ℋ` (`param_one_centre`), and the function `Φ_τ` has at `ℋ` the
value `b₁ τ`, the term at `U_n` (`boundaryMoveFn_eq_config`), and at `0` the value `b₀ τ`, the term at `U_{n+1}` (`boundaryMoveFn_zero`), then
the potentials have the sum of the differences. -/
theorem BoundarySetting.sum_boundaryPot_eq
    (h : BoundarySetting O U' v g A V A' α T τ near w d₀ Nc κ B₀ Bb η ts cζ Finset.univ) (hκ : 1 ≤ κp)
    {ℋ : Form1 N (SequenceAverages.N0 S)}
    (hone : ∀ i ∈ T, rangedField O (Quad.move U' v) g A (τ i).idx.hat (Finset.univ \ (τ i).idx.hat) (fun _ => 1) = ℋ)
    {b₀ b₁ : ι → ℂ} (h₁ : ∀ i ∈ T, (τ i).Φ ℋ = b₁ i) (h₀ : ∀ i ∈ T, (τ i).Φ 0 = b₀ i) :
    ∑ Y ∈ Cubes.domains (scaleCells S n), boundaryPot O (Quad.move U' v) g A T τ Y = ∑ i ∈ T, (b₁ i - b₀ i) :=
  (h.sum_boundaryPot hκ).trans (Finset.sum_congr rfl fun i hi => by rw [hone i hi, h₁ i hi, h₀ i hi])

end Sum

end CoreLean.WilsonLoop

end
