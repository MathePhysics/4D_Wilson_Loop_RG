module

public import CoreLean.WilsonLoop.Core.BoundaryIdentity
public import CoreLean.WilsonLoop.Core.BoundaryMoveSize
public import CoreLean.WilsonLoop.Core.StepRestParts

@[expose] public section

/-! # A boundary term at the two backgrounds of a step

Core, the remark before `prop:boundary-potentials` (`BALABAN_CORE.tex`, l. 14425): for the form `𝓗` of the fluctuation the function `Φ_𝐁` of a boundary term
takes at `𝓗` the value of the term at the background `U_n` and at its boundary fields, and at `0` that at `U_{n+1}`.

* `boundaryMoveFn_eq_of_agree`: the value at `𝓗`, for a configuration which agrees on the support with the transform of `e^{ia₀𝓗}U₀` by the canonical
  transformation.
* `boundaryMoveFn_zero_eq_of_agree`: the value at `0`, for a configuration which agrees with `U₀` on the support.
* `StepWalkField.fieldBounds_univ`, `StepWalkField.smallMove`: the form of the fluctuation is a small move.
* `StepWalkField.eq_pairTransformation`: the minimal configuration in the axial gauge is the transform by the canonical transformation.
* `BoundaryLink`: what the identity uses of one term, its support, and the bonds of its boundary field.
* `StepWalkField.isExponentPart_boundaryTerms`: the differences of the boundary terms at the two backgrounds are a part of the exponent. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages LatticePaths RelativeAverage RegularAverages
  AxialStraightLattice RetainedGauge RetainedUnit AverageHolo PairConcrete RetainedAdmissiblePair WalkLocal
  RetainedSmallField SequenceOperators RetainedVariational

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Cfg[" S "]" => Config N (SequenceAverages.N0 S)
local notation "Forms[" S "]" => Form1 N (SequenceAverages.N0 S)

section Term

variable {S : SeqDom} {π : CubeGrid (SequenceAverages.N0 S)} {j : ℕ} {P : Type*}

/-- **The value of `Φ_𝐁` at the form of the fluctuation** (Core, the remark before `prop:boundary-potentials`): if `U_n` agrees on a set `Z` with the
transform of `e^{ia₀𝓗}U₀` by `u_𝓗`, and the boundary fields `h` of `U₀` and `h'` of `U_n` are formed with the same local values `𝔳`, then `Φ_𝐁(𝓗)` is the term
at `U_n`, its current, and `h'`. The set `Z` contains the support and the blocks of the bonds of the boundary field. -/
theorem boundaryMoveFn_eq_of_agree {h₀ : ℕ} {c C : ℝ} (K : MoveConst G h₀ c C) (hS : MoveSeq h₀ S) (hG : G.LieInput)
    {B : BoundaryFamily N π j P} {𝒟 : Set (Finset π.Idx)} {𝔘 : (X : Finset π.Idx) → Set (PairOn N (B.support X))}
    {Ω : ℕ → Finset Fine[S]} {ρ : BoundaryRadii} {geo : BoundaryGeometry π} {Sb : ℕ → Set (Fin 4 × Fine[S])}
    {adm : Finset π.Idx → Set (Fine[S] → GLN)} (hB : B.IsBoundaryShape G 𝒟 𝔘 Ω ρ geo Sb adm) {X : Finset π.Idx} (hX : X ∈ 𝒟)
    (hint : B.InteriorLocal X) {F : ScaleForms N (SequenceAverages.N0 S)} (hF : ∀ i μ x, F i μ x ∈ G.lie) {p : P} {U₀ Un : Cfg[S]}
    {ℋ : Forms[S]} {α : ℝ} {W : Set (Fin 4 × Fine[S])} {𝔅 : Set (BPt S)} (hs : SmallMove G S c U₀ 0 (moveForm hG S W ℋ) α 𝔅)
    (hY : ∀ x ∈ B.support X, x ∈ blockSet S 𝔅) (hℋ : ∀ ν x, ℋ ν x ∈ G.lie)
    (hWY : ∀ μ x, x ∈ B.support X → x + unit _ μ ∈ B.support X → (μ, x) ∈ W)
    (hWb : ∀ x ∈ B.support X, ∀ p : BPt S, S.ef x ∈ S.Δy p.val → ∀ μ z, S.ef z ∈ S.Δy p.val →
      S.ef (z + unit _ μ) ∈ S.Δy p.val → (μ, z) ∈ W) (hadm : (1 : Fine[S] → GLN) ∈ adm X) {Z : Set Fine[S]} (hsupp : ∀ x ∈ B.support X, x ∈ Z)
    (hWf : ∀ (i : Fin j) μ x, (μ, x) ∈ geo.boundaryBondsIn Sb (B.support X) (i + 1) → x ∈ B.support X ∧
      SFCov.ups (SequenceAverages.hS S) S.mT S.k i (crd S i (S.ef x)) = x ∧ ∃ p₁ p₂ : BPt S, MoveBlocks S U₀ α 𝔅 i p₁ p₂ μ (crd S i (S.ef x)) ∧
        twoBlocks S p₁ p₂ ⊆ Z ∧ ∀ ν z, z ∈ twoBlocks S p₁ p₂ → z + unit _ ν ∈ twoBlocks S p₁ p₂ → (ν, z) ∈ W)
    (hw : ∀ x, pairTransformation S U₀ 0 ℋ x ∈ G.carrier)
    (hUn : ∀ μ, ∀ x ∈ bondsOf Z μ, Un μ x = (moveC U₀ (aC S • ℋ)).gauge (pairTransformation S U₀ 0 ℋ) μ x)
    {h h' : Fin j → Forms[S]} (hh' : ∀ i μ x, h' i μ x ∈ G.lie) {𝔳 : Fin j → Fin 4 → Fine[S] → GLN}
    (hval : ∀ (i : Fin j) μ x, (μ, x) ∈ geo.boundaryBondsIn Sb (B.support X) (i + 1) →
      h i μ x = boundaryValue 1 1 (averaged S U₀ i μ (crd S i (S.ef x))) (𝔳 i μ x) ∧
        ‖((averaged S U₀ i μ (crd S i (S.ef x)) * (𝔳 i μ x)⁻¹ : GLN) : Mat) - 1‖ < 1)
    (hval' : ∀ (i : Fin j) μ x, (μ, x) ∈ geo.boundaryBondsIn Sb (B.support X) (i + 1) →
      h' i μ x = boundaryValue 1 1 (averaged S Un i μ (crd S i (S.ef x))) (𝔳 i μ x))
    (hdom : boundaryTriple hG U₀ 0 0 W (B.support X) (geo.boundaryBondsIn Sb (B.support X)) 1 h ℋ ∈ B.domain X F p) :
    boundaryMoveFn hG B X F p U₀ 0 0 W (geo.boundaryBondsIn Sb (B.support X)) 1 h ℋ =
      B X (pairRestrict (B.support X) (Un, current (aC S) hG Un)) F p 1 h' := by
  have h0 : ∀ ν x, (0 : Forms[S]) ν x ∈ G.lie := fun _ _ => G.zero_mem_lie
  have e0 : moveC U₀ (aC S • (0 : Forms[S])) = U₀ := by rw [smul_zero, AverageHolo.moveC_zero]
  set w := pairTransformation S U₀ 0 ℋ with hwdef
  set V : Cfg[S] := (moveC (moveC U₀ (aC S • 0)) (aC S • ℋ)).gauge w with hV
  have hVn : ∀ μ, ∀ x ∈ bondsOf Z μ, Un μ x = V μ x := fun μ x hx => by rw [hUn μ x hx, hV, e0]
  have key := boundaryMoveFn_eq_config K hS hG hB hX hint hF hs hY h0 h0 hℋ hWY hWb (r := 1) (fun _ => G.carrier.one_mem) hadm
    (fun i μ x hx => ⟨(hWf i μ x hx).1, by
      obtain ⟨-, -, p₁, p₂, h1, -, h2⟩ := hWf i μ x hx
      exact ⟨p₁, p₂, h1, h2⟩⟩) hh' (fun i μ x hx => ?_) hdom hw hV
  · rw [key]
    have hUU : ∀ ν, ∀ x ∈ bondsOf (B.support X : Set Fine[S]) ν, V ν x = Un ν x := fun ν x hx => (hVn ν x ⟨hsupp _ hx.1, hsupp _ hx.2⟩).symm
    refine (hint F p _ _ 1 h' (funext fun b => hUU _ _ ⟨(mem_bondsIn.1 b.2).1, (mem_bondsIn.1 b.2).2⟩) fun b hb => ?_).2
    change current (aC S) hG V b.1.1 b.1.2 + Ad (w b.1.2) 0 = current (aC S) hG Un b.1.1 b.1.2
    rw [current_congr_interior hG hUU hb, show Ad (w b.1.2) (0 : Mat) = 0 by rw [Ad, mul_zero, zero_mul], add_zero]
  · obtain ⟨-, hup, p₁, p₂, hbb, hZ, -⟩ := hWf i μ x hx
    have hav : averaged S Un i μ (crd S i (S.ef x)) = averaged S V i μ (crd S i (S.ef x)) :=
      averaged_congr_of_bondBlocks hS.mT_le hbb.toBondBlocks fun ρ z h1 h2 => hVn ρ z ⟨hZ h1, hZ h2⟩
    obtain ⟨h1, h2⟩ := hval i μ x hx
    have h3 := boundaryValue_of_move (A := 0) (ℋ := ℋ) (Un := V) ((Nat.le_succ i).trans hbb.le) hV μ (crd S i (S.ef x)) (𝔳 := 𝔳 i μ x) (by rw [e0]; exact h2)
    rw [hval' i μ x hx, hav, h3, e0, ← h1, hup]

/-- **The value of `Φ_𝐁` at `0`** is the term at a configuration which agrees with `U₀` on the support, at its current and at the boundary field `h`. -/
theorem boundaryMoveFn_zero_eq_of_agree {h₀ : ℕ} {c C : ℝ} (K : MoveConst G h₀ c C) (hS : MoveSeq h₀ S) (hG : G.LieInput)
    {B : BoundaryFamily N π j P} {X : Finset π.Idx} (hint : B.InteriorLocal X) {F : ScaleForms N (SequenceAverages.N0 S)} {p : P} {U₀ Un : Cfg[S]}
    {α : ℝ} {𝔅 : Set (BPt S)} (hs : SmallMove G S c U₀ 0 0 α 𝔅) {W : Set (Fin 4 × Fine[S])} {Sb : ℕ → Set (Fin 4 × Fine[S])} {h : Fin j → Forms[S]}
    (hb : ∀ (i : Fin j) μ x, (μ, x) ∈ Sb (i + 1) →
      (∃ p₁ p₂ : BPt S, MoveBlocks S U₀ α 𝔅 i p₁ p₂ μ (crd S i (S.ef x))) ∧ h i μ x ∈ G.lieC ∧ ‖h i μ x‖ ≤ 1 / 16)
    (hUn : ∀ μ, ∀ x ∈ bondsOf (B.support X : Set Fine[S]) μ, U₀ μ x = Un μ x) :
    boundaryMoveFn hG B X F p U₀ 0 0 W Sb 1 h 0 = B X (pairRestrict (B.support X) (Un, current (aC S) hG Un)) F p 1 h := by
  have e0 : moveC U₀ (aC S • (0 : Forms[S])) = U₀ := by rw [smul_zero, AverageHolo.moveC_zero]
  rw [boundaryMoveFn_zero K hS hG hs hb, e0, add_zero]
  exact (hint F p _ _ 1 h (funext fun b => hUn _ _ ⟨(mem_bondsIn.1 b.2).1, (mem_bondsIn.1 b.2).2⟩) fun b hb => current_congr_interior hG hUn hb).2

/-- **What the identity of a boundary term uses**: the term has the shape of the density and reads the current at the interior bonds; its support lies in `Z`;
the bonds `W` on which the form is read contain those of the support and of the blocks which meet it; and at each bond of the boundary field in the support the
two blocks lie in `Z`, and their bonds in `W`. -/
structure BoundaryLink (S : SeqDom) {π : CubeGrid (SequenceAverages.N0 S)} {j : ℕ} (G : GaugeGroup N) (Z : Set Fine[S]) (B : BoundaryFamily N π j P)
    (X : Finset π.Idx) (W : Set (Fin 4 × Fine[S])) (geo : BoundaryGeometry π) (Sb : ℕ → Set (Fin 4 × Fine[S])) : Prop where
  shape : ∃ (𝒟 : Set (Finset π.Idx)) (𝔘 : (X : Finset π.Idx) → Set (PairOn N (B.support X))) (Ω : ℕ → Finset Fine[S]) (ρ : BoundaryRadii)
    (adm : Finset π.Idx → Set (Fine[S] → GLN)), B.IsBoundaryShape G 𝒟 𝔘 Ω ρ geo Sb adm ∧ X ∈ 𝒟 ∧ (1 : Fine[S] → GLN) ∈ adm X
  interior : B.InteriorLocal X
  support : ∀ x ∈ B.support X, x ∈ Z
  bonds : ∀ μ x, x ∈ B.support X → x + unit _ μ ∈ B.support X → (μ, x) ∈ W
  blocks : ∀ x ∈ B.support X, ∀ p : BPt S, S.ef x ∈ S.Δy p.val → ∀ μ z, S.ef z ∈ S.Δy p.val → S.ef (z + unit _ μ) ∈ S.Δy p.val → (μ, z) ∈ W
  field : ∀ (i : Fin j) μ x, (μ, x) ∈ geo.boundaryBondsIn Sb (B.support X) (i + 1) → x ∈ B.support X ∧
    SFCov.ups (SequenceAverages.hS S) S.mT S.k i (crd S i (S.ef x)) = x ∧ ∃ p₁ p₂ : BPt S, BondBlocks S i p₁ p₂ μ (crd S i (S.ef x)) ∧
      twoBlocks S p₁ p₂ ⊆ Z ∧ ∀ ν z, z ∈ twoBlocks S p₁ p₂ → z + unit _ ν ∈ twoBlocks S p₁ p₂ → (ν, z) ∈ W

end Term

section Setting

variable {hG : G.LieInput} {R₀ : SeqDom} {P₀ : DerivedConstants hG R₀.L} {ν : SettingNumbers} {κ mm aV0 aV1 B₃ εBF cloc : ℝ} {k n mM : ℕ}
  {𝒢 : StepGeometry hG R₀ P₀ ν κ mm aV0 aV1 B₃ εBF cloc k n mM} {rM : ℝ} {F : WalkNums} {hj : n < 𝒢.S.k} {mw : ℕ}
  {hmw' : mw ≤ (oldSeq 𝒢.S n).mM} {hC : RetainedBaseCells (oldSeq 𝒢.S n) mw} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
  {O : StepObjs hG rM F hj hmw' hC 𝒢.ΩD 𝒢.Q 𝒢.D.U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇} {g : ℝ} {𝒜 : Set 𝒢.Fld} {Bb ε : ℝ}
  {ℋ : 𝒢.Fld → Form1 N (SequenceAverages.N0 𝒢.S)}

/-- **The numbers of the form of the fluctuation** are at most `η₀` on the torus. -/
theorem StepWalkField.fieldBounds_univ (h : StepWalkField O g 𝒜 Bb ε ℋ) {m₁ R₁ : ℕ} {CS δ₀ : ℝ}
    (hsz : StepSizes 𝒢.S n mw hmw' hC (F.δ / 4) m₁ R₁ CS δ₀) (hC₁₉ : 0 ≤ C₁₉) (hβ : 0 ≤ F.β) (hβ1 : F.β ≤ 1) (hL : 11 ≤ 𝒢.S.L) (hκp : 0 < κp)
    {A : 𝒢.Fld} (hA : A ∈ 𝒜) : FieldBounds 𝒢.S Set.univ n 𝒢.D.U F.β (2 * (𝒢.S.L : ℝ) ^ 3 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb) (ℋ A) := by
  have hdat := StepObjs.fieldData_background O (X := Finset.univ) (Z := Finset.univ \ Finset.univ) (h.rows A hA) Finset.sdiff_disjoint
  have hb := rangedField_pairBounds (W := Set.univ) (V := 𝒢.D.U) (A' := 0) (α := 0) (i := n) (p := fun _ => 1) hdat
    (StepObjs.fieldNums_background O hsz hC₁₉ hβ (by omega) (h.rows_le A hA)) hL hβ1
        (cube_layerOmega_le (layerOmega_eq_walkSeq 𝒢.S n mw hmw' hC F ▸ hsz.exp4))
    (fun μ x => G.unitary _ (𝒢.D.U_G μ x)) le_rfl (fun x _ => (mem_Omega_sc_walk 𝒢.S n mw hmw' hC x).2) le_rfl (by rw [mul_zero]; exact zero_le_one)
    (by rw [O.bg.conf]; exact pairOver_zero _ _) fun _ => by rw [norm_one]; exact Real.one_lt_exp_iff.2 hκp
  rw [h.one A hA Finset.univ] at hb
  exact hb.mono_h (le_of_eq (by rw [show n - n - 1 = 0 by omega, pow_zero, mul_one]))

/-- **The form of the fluctuation is a small move** of the background, and so is its part on a set of bonds. -/
theorem StepWalkField.smallMove (h : StepWalkField O g 𝒜 Bb ε ℋ) {m₁ R₁ : ℕ} {CS δ₀ : ℝ}
    (hsz : StepSizes 𝒢.S n mw hmw' hC (F.δ / 4) m₁ R₁ CS δ₀) (hC₁₉ : 0 ≤ C₁₉) (hβ : 0 ≤ F.β) (hβ1 : F.β ≤ 1) (hL : 11 ≤ 𝒢.S.L) (hκp : 0 < κp)
    {c α : ℝ} (hc : 2 * (𝒢.S.L : ℝ) ^ 3 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb ≤ c) (hbase : SmallMove G (oldSeq 𝒢.S n) c 𝒢.D.U 0 0 α Set.univ) {A : 𝒢.Fld}
    (hA : A ∈ 𝒜) (W : Set (Fin 4 × Fine[oldSeq 𝒢.S n])) : SmallMove G (oldSeq 𝒢.S n) c 𝒢.D.U 0 (moveForm hG (oldSeq 𝒢.S n) W (ℋ A)) α Set.univ := by
  have hm : ∀ ν x, ℋ A ν x ∈ G.lieC := fun ν x => GaugeGroup.lie_subset_lieC (h.lie A hA ν x)
  rw [moveForm_of_mem (S := oldSeq 𝒢.S n) hm]
  exact smallMove_cutForm hbase (fun b _ => ⟨Set.mem_univ _, Set.mem_univ _⟩) hm (h.fieldBounds_univ hsz hC₁₉ hβ hβ1 hL hκp hA) hc

/-- **The minimal configuration in the axial gauge is the transform by the canonical transformation** `u_𝓗` (Core, `thm:background-field`(iii)). -/
theorem StepWalkField.eq_pairTransformation (h : StepWalkField O g 𝒜 Bb ε ℋ) {m₁ R₁ : ℕ} {CS δ₀ : ℝ}
    (hsz : StepSizes 𝒢.S n mw hmw' hC (F.δ / 4) m₁ R₁ CS δ₀) (hC₁₉ : 0 ≤ C₁₉) (hβ : 0 ≤ F.β) (hβ1 : F.β ≤ 1) (hL : 11 ≤ 𝒢.S.L) (hκp : 0 < κp)
    {h₀ : ℕ} {c C α : ℝ} (K : MoveConst G h₀ c C) (hS : MoveSeq h₀ (oldSeq 𝒢.S n)) (hc : 2 * (𝒢.S.L : ℝ) ^ 3 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb ≤ c)
    (hbase : SmallMove G (oldSeq 𝒢.S n) c 𝒢.D.U 0 0 α Set.univ) {A : 𝒢.Fld} (hA : A ∈ 𝒜) {Un : Config N (SequenceAverages.N0 𝒢.S)}
    (hmin : RetainedVariational.SupportedMinimalField (oldSeq 𝒢.S n) hG 𝒢.W aV0 (movedData 𝒢.S n 𝒢.D.U (Bprime O.σ ((g : ℂ) • A))) (restrictSupport (oldSeq 𝒢.S n) 𝒢.W Un))
    (hax : InAxialGauge (oldSeq 𝒢.S n) .mean 𝒢.D.U Un) :
    (∀ x, pairTransformation (oldSeq 𝒢.S n) 𝒢.D.U 0 (ℋ A) x ∈ G.carrier) ∧ ∀ μ, ∀ x ∈ bondsOf 𝒢.W μ,
      Un μ x = (moveC 𝒢.D.U (aC 𝒢.S • ℋ A)).gauge (pairTransformation (oldSeq 𝒢.S n) 𝒢.D.U 0 (ℋ A)) μ x := by
  obtain ⟨u, -, hu, hUn⟩ := (h.minimal A hA Un hmin).1
  have hs := h.smallMove hsz hC₁₉ hβ hβ1 hL hκp hc hbase hA Set.univ
  have hcut : moveForm hG (oldSeq 𝒢.S n) Set.univ (ℋ A) = ℋ A := by
    rw [moveForm_of_mem (S := oldSeq 𝒢.S n) fun ν x => GaugeGroup.lie_subset_lieC (h.lie A hA ν x)]
    funext μ x
    exact ite_eq_left (Set.mem_univ _)
  rw [hcut] at hs
  have e0 : moveC 𝒢.D.U (aC (oldSeq 𝒢.S n) • (0 : Form1 N (SequenceAverages.N0 𝒢.S))) = 𝒢.D.U := by rw [smul_zero, AverageHolo.moveC_zero]
  have hprin : u = pairTransformation (oldSeq 𝒢.S n) 𝒢.D.U 0 (ℋ A) := by
    rw [hu hax]
    funext x
    refine Eq.trans ?_ ((congrArg (fun V => principalAdmissibleTransformation (oldSeq 𝒢.S n) .mean V (moveC V (aC 𝒢.S • ℋ A)) x) e0).symm.trans
      (K.principal (oldSeq 𝒢.S n) hS 𝒢.D.U 0 (ℋ A) α Set.univ hs x (Set.mem_univ _)))
    exact congrArg (fun V => principalAdmissibleTransformation (oldSeq 𝒢.S n) .mean 𝒢.D.U V x) (expMul_eq_moveC (S := 𝒢.S) 𝒢.D.U (ℋ A))
  refine ⟨fun x => K.real (oldSeq 𝒢.S n) hS 𝒢.D.U 0 (ℋ A) α Set.univ hs (fun _ _ _ _ => G.zero_mem_lie) (fun ν x _ _ => h.lie A hA ν x) x (Set.mem_univ _), fun μ x hx => ?_⟩
  rw [hUn μ x hx, hprin]
  exact congrArg (fun V : Config N (SequenceAverages.N0 𝒢.S) => V.gauge (pairTransformation (oldSeq 𝒢.S n) 𝒢.D.U 0 (ℋ A)) μ x)
    (expMul_eq_moveC (S := 𝒢.S) 𝒢.D.U (ℋ A))

open Classical in
/-- **The boundary terms and the relic terms as a part of the exponent** (Core, `prop:boundary-potentials` and the remark before it): the functions of the
moves are those of the terms, up to a constant, and the boundary fields of the two backgrounds are formed with the same local values. -/
theorem StepWalkField.isExponentPart_boundaryTerms (h : StepWalkField O g 𝒜 Bb ε ℋ) {m₁ R₁ : ℕ} {CS δ₀ : ℝ}
    (hsz : StepSizes 𝒢.S n mw hmw' hC (F.δ / 4) m₁ R₁ CS δ₀) (hC₁₉ : 0 ≤ C₁₉) (hβ : 0 ≤ F.β) (hβ1 : F.β ≤ 1) (hL : 11 ≤ 𝒢.S.L) (hR : 8 ≤ 𝒢.S.R)
    {κ' : ℝ} (hκ : 5 * (kappaC + 7) ≤ κ') (hκp : 2 ^ 10 * κ' ≤ κp) {cζ : ℝ} (hcζ : 0 ≤ cζ)
    (hζ : ∀ (k : Fin 4 → Fin (StepCubes.stepQ 𝒢.S n)) X, ZetaBounds 𝒢.S X n cζ (StepCubes.stepZeta 𝒢.S n k)) {ts η : ℝ}
    (hη0 : 0 < η) (hη : 2 * η ≤ ts) (hη₀ : 2 * (𝒢.S.L : ℝ) ^ 3 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb ≤ η)
    {ι : Type*} {T : Finset ι} {τ : ι → BoundaryTerm N 𝒢.S n hj.le} {near : ι → Prop} {w : ι → ℝ} {d₀ : ℕ} {Nc : Fin (n + 1) → ℝ} {B₀ : ℝ}
    (hlay : ∀ i ∈ T, ∀ x ∈ fineSet 𝒢.S (τ i).dom, oldScale 𝒢.S n mw hmw' hC x ≤ (τ i).lay)
    (hterm : ∀ i ∈ T, GuardedFam hG 𝒢.S (τ i).dom (τ i).inner n F.β 𝒢.D.U ts (nearFactor 𝒢.S n F d₀) (τ i).Φ (w i * Real.exp (-(κ' * (τ i).idx.size))))
    (hw : ∀ i ∈ T, 0 ≤ w i) (hd₀ : 0 < d₀)
    (hball : ∀ x, ∀ z ∈ 𝒢.S.Ω (n + 1), dist x z < ((d₀ + 𝒢.S.L ^ n : ℕ) : ℝ) * eta 𝒢.S.L 𝒢.S.k → x ∈ 𝒢.S.Ω n)
    (hnear : ∀ i ∈ T, near i → ∀ x ∈ fineSet 𝒢.S (τ i).dom, ∀ z ∈ 𝒢.S.Ω (n + 1),
      ((d₀ + 2 * 𝒢.S.L ^ n : ℕ) : ℝ) * eta 𝒢.S.L 𝒢.S.k ≤ dist (𝒢.S.ef x) z)
    (hinner : ∀ i ∈ T, ∀ x ∈ fineSet 𝒢.S (τ i).inner, ∀ z ∈ 𝒢.S.Ω (n + 1),
      ((d₀ + 2 * 𝒢.S.L ^ n : ℕ) : ℝ) * eta 𝒢.S.L 𝒢.S.k ≤ dist (𝒢.S.ef x) z)
    (hcount : ∀ (i : Fin (n + 1)) (Δ : (FinerIdx.grid hj.le i).Idx),
      ∑ t ∈ T.filter near with max (τ t).lay (τ t).idx.1 = (i : ℕ) ∧
        Δ ∈ CubeGrid.cover (FinerIdx.grid hj.le (τ t).idx.1) (FinerIdx.grid hj.le i) (τ t).idx.2,
          w t * Real.exp (-((kappaC + 1) * (τ t).idx.size)) ≤ Nc i)
    (hfar : ∀ i ∈ T, ¬ near i → 6 * (𝒢.S.L : ℝ) ^ (n + 1 - ((τ i).idx.1 : ℕ)) ≤ (τ i).idx.size)
    (hinj : ∀ i ∈ T, ∀ i' ∈ T, ¬ near i → ¬ near i' → (τ i).idx = (τ i').idx → i = i') (hB : ∀ i ∈ T, ¬ near i → w i ≤ B₀) (hB₀ : 0 ≤ B₀)
    -- the move
    {h₀ : ℕ} {c C α : ℝ} (K : MoveConst G h₀ c C) (hS : MoveSeq h₀ (oldSeq 𝒢.S n)) (hc : 2 * (𝒢.S.L : ℝ) ^ 3 * FieldNums.η₀ hmw' hC F κp C₁₉ Bb ≤ c)
    (hbase : SmallMove G (oldSeq 𝒢.S n) c 𝒢.D.U 0 0 α Set.univ)
    (hplaq : ∀ i ≤ (oldSeq 𝒢.S n).k, ∀ μ ν x, μ ≠ ν → PlaqIn (𝒢.W ∩ (oldSeq 𝒢.S n).ef ⁻¹' (oldSeq 𝒢.S n).Ω i) μ ν x →
      hs ((CoreLean.plaq 𝒢.D.U μ ν x : Mat) - 1) ≤ α * (a0 (oldSeq 𝒢.S n) / sp (oldSeq 𝒢.S n).L (oldSeq 𝒢.S n).k i) ^ 2)
    {Un : 𝒢.Fld → Config N (SequenceAverages.N0 𝒢.S)}
    (hmin : ∀ A ∈ 𝒜, SupportedMinimalField (oldSeq 𝒢.S n) hG 𝒢.W aV0 (movedData 𝒢.S n 𝒢.D.U (Bprime O.σ ((g : ℂ) • A)))
      (restrictSupport (oldSeq 𝒢.S n) 𝒢.W (Un A))) (hax : ∀ A ∈ 𝒜, InAxialGauge (oldSeq 𝒢.S n) .mean 𝒢.D.U (Un A))
    -- the terms and their boundary fields
    {P : Type*} {idx : ι → FinerIdx (S := 𝒢.S) hj.le} {𝔅 : (i : ι) → BoundaryFamily N (FinerIdx.grid (S := 𝒢.S) hj.le (idx i).1) (idx i).1 P} {Wb : ι → Set (Fin 4 × Fine[𝒢.S])}
    {geo : (i : ι) → BoundaryGeometry (FinerIdx.grid (S := 𝒢.S) hj.le (idx i).1)} {Sb : ℕ → Set (Fin 4 × Fine[𝒢.S])}
    (hlink : ∀ i ∈ T, BoundaryLink (oldSeq 𝒢.S n) G 𝒢.W (𝔅 i) (idx i).2 (Wb i) (geo i) Sb)
    {Fl : ScaleForms N (SequenceAverages.N0 𝒢.S)} (hFl : ∀ i μ x, Fl i μ x ∈ G.lie) {p : P} {b : ℕ → Forms[𝒢.S]} {b' : 𝒢.Fld → ℕ → Forms[𝒢.S]}
    (hb' : ∀ A ∈ 𝒜, ∀ i μ x, b' A i μ x ∈ G.lie) {𝔳 : ℕ → Fin 4 → Fine[𝒢.S] → GLN}
    (hval : ∀ t ∈ T, ∀ (i : Fin (idx t).1) μ x, (μ, x) ∈ (geo t).boundaryBondsIn Sb ((𝔅 t).support (idx t).2) (i + 1) →
      b i μ x = boundaryValue 1 1 (averaged (oldSeq 𝒢.S n) 𝒢.D.U i μ (crd (oldSeq 𝒢.S n) i ((oldSeq 𝒢.S n).ef x))) (𝔳 i μ x) ∧
        ‖((averaged (oldSeq 𝒢.S n) 𝒢.D.U i μ (crd (oldSeq 𝒢.S n) i ((oldSeq 𝒢.S n).ef x)) * (𝔳 i μ x)⁻¹ : GLN) : Mat) - 1‖ < 1 ∧
        b i μ x ∈ G.lieC ∧ ‖b i μ x‖ ≤ 1 / 16)
    (hval' : ∀ A ∈ 𝒜, ∀ t ∈ T, ∀ (i : Fin (idx t).1) μ x, (μ, x) ∈ (geo t).boundaryBondsIn Sb ((𝔅 t).support (idx t).2) (i + 1) →
      b' A i μ x = boundaryValue 1 1 (averaged (oldSeq 𝒢.S n) (Un A) i μ (crd (oldSeq 𝒢.S n) i ((oldSeq 𝒢.S n).ef x))) (𝔳 i μ x))
    (hdom : ∀ A ∈ 𝒜, ∀ t ∈ T, boundaryTriple (S := oldSeq 𝒢.S n) hG 𝒢.D.U 0 0 (Wb t) ((𝔅 t).support (idx t).2)
      ((geo t).boundaryBondsIn Sb ((𝔅 t).support (idx t).2)) 1 (fun i : Fin (idx t).1 => b i) (ℋ A) ∈ (𝔅 t).domain (idx t).2 Fl p)
    (hΦ : ∀ t ∈ T, ∃ z : ℂ, ∀ H, (τ t).Φ H = boundaryMoveFn (S := oldSeq 𝒢.S n) hG (𝔅 t) (idx t).2 Fl p 𝒢.D.U 0 0 (Wb t)
      ((geo t).boundaryBondsIn Sb ((𝔅 t).support (idx t).2)) 1 (fun i : Fin (idx t).1 => b i) H - z) :
    IsExponentPart 𝒜 κ' (2 ^ 27 * (1 + 3 * cζ) * (η / ts) *
        (nearFactor 𝒢.S n F d₀ * ∑ i : Fin (n + 1), (𝒢.S.L : ℝ) ^ (4 * (n - (i : ℕ))) *
          ((𝒢.S.L : ℝ) ^ 3 * layerOmega 𝒢.S F) ^ (n - (i : ℕ) - 1) * Nc i + PolymerGrid.D7 * B₀))
      (fun A => ∑ t ∈ T, (𝔅 t (idx t).2 (pairRestrict _ (Un A, current (aC 𝒢.S) hG (Un A))) Fl p 1 (fun i => b' A i) -
        𝔅 t (idx t).2 (pairRestrict _ (𝒢.D.U, current (aC 𝒢.S) hG 𝒢.D.U)) Fl p 1 fun i => b i))
      fun Y A => boundaryPot O (WalkFamilies.Quad.move 𝒢.D.U (WalkFamilies.bgV hG (WalkFamilies.walkSeq 𝒢.S n mw hmw' hC) 𝒢.D.U)) g A T τ Y := by
  have hκp0 : 0 < κp := by
    have h1 : 0 < kappaC := kappaC_pos
    linarith only [h1, hκ, hκp]
  choose! z hz using hΦ
  have hV := h.isExponentPart_boundary hsz hC₁₉ hβ hβ1 hL hR hκ hκp hcζ hζ hη0 hη hη₀ hlay hterm hw hd₀ hball hnear hinner hcount hfar hinj hB hB₀
    (b₁ := fun A t => 𝔅 t (idx t).2 (pairRestrict _ (Un A, current (aC 𝒢.S) hG (Un A))) Fl p 1 (fun i => b' A i) - z t)
    (b₀ := fun t => 𝔅 t (idx t).2 (pairRestrict _ (𝒢.D.U, current (aC 𝒢.S) hG 𝒢.D.U)) Fl p 1 (fun i => b i) - z t)
    (fun A hA t ht => by
      obtain ⟨hw', hUn⟩ := h.eq_pairTransformation hsz hC₁₉ hβ hβ1 hL hκp0 K hS hc hbase hA (hmin A hA) (hax A hA)
      obtain ⟨⟨𝒟, 𝔘, Ω, ρ, adm, hsh, hX, h1⟩, hint, hsupp, hWY, hWb, hWf⟩ := hlink t ht
      rw [hz t ht]
      exact congrArg (· - z t) (boundaryMoveFn_eq_of_agree (S := oldSeq 𝒢.S n) K hS hG hsh hX hint hFl
        (h.smallMove hsz hC₁₉ hβ hβ1 hL hκp0 hc hbase hA (Wb t)) (fun _ _ => Set.mem_univ _) (h.lie A hA) hWY hWb h1 hsupp
        (fun i μ x hx => by
          obtain ⟨a1, a2, p₁, p₂, hbb, hZ, a3⟩ := hWf i μ x hx
          exact ⟨a1, a2, p₁, p₂, hbb.move hbase.nonneg (Set.mem_univ _) (Set.mem_univ _) hZ (hplaq _ ((Nat.le_succ _).trans hbb.le)), hZ, a3⟩) hw' hUn (fun i => hb' A hA i)
        (fun i μ x hx => ⟨(hval t ht i μ x hx).1, (hval t ht i μ x hx).2.1⟩) (hval' A hA t ht) (hdom A hA t ht)))
    (fun t ht => by
      obtain ⟨-, hint, -, -, -, hWf⟩ := hlink t ht
      rw [hz t ht]
      exact congrArg (· - z t) (boundaryMoveFn_zero_eq_of_agree (S := oldSeq 𝒢.S n) K hS hG hint hbase (fun i μ x hx => by
        obtain ⟨-, -, p₁, p₂, hbb, hZ, -⟩ := hWf i μ x hx
        exact ⟨⟨p₁, p₂, hbb.move hbase.nonneg (Set.mem_univ _) (Set.mem_univ _) hZ (hplaq _ ((Nat.le_succ _).trans hbb.le))⟩, (hval t ht i μ x hx).2.2⟩) fun _ _ _ => rfl))
  exact ⟨fun A hA => (hV.sum A hA).trans (Finset.sum_congr rfl fun t _ => sub_sub_sub_cancel_right _ _ _), hV.bound, hV.cont, hV.congr⟩

end Setting

end CoreLean.WilsonLoop

end
