module

public import CoreLean.WilsonLoop.Core.StepArgExplicit
public import CoreLean.WilsonLoop.Core.FinerGauge
public import CoreLean.WilsonLoop.Core.FlatNumbers
public import CoreLean.WilsonLoop.Core.ReadPart
public import CoreLean.WilsonLoop.Core.BoundaryIdentity
public import CoreLean.LARestrForms
public import CoreLean.RegularOn

@[expose] public section

/-!
# A step's argument at the edge of the support of the label

Core, `def:other-terms`(ii): the pairs of a boundary term are pairs on the part `Z` of its support in the support of the label, so the conditions (E1), (E3), (E4) are given
for the plaquettes in `Z` only. A step reads the pair on the bonds of `Z`. A representative of the pair is chosen with the forms `0` off `Z`, and with any gauge field which
agrees with that of the pair on the bonds of `Z`: with the gauge field of the pair itself, whose regularity on a margin about `Z` is known, or with the gauge field `1` off `Z`.

* `edgeU`, `edgeA`, `edgeP`, with `restrK`, `restrψ`: the fields which are trivial off `Z`.
* `ExplicitConditions.edge`: they satisfy the explicit conditions with the same radii.
* `ExplicitConditions.represents_edge`: they represent the pair.
-/

open Set

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators WalkLocal RetainedGauge RetainedUnit RetainedVariational RetainedSmallField WalkFamilies LatticePaths
  MovedPlaquette SpaceStability PairConcrete

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The gauge field on the bonds of `Z`, and `1` at the other bonds. -/
def edgeU (S : SeqDom) (Z : Set (Tor (ellT S.L S.mT))) (U : Config N (SequenceAverages.N0 S)) : Config N (SequenceAverages.N0 S) :=
  fun μ x => if x ∈ bondsOf (RetainedSmallField.fineSet S Z) μ then U μ x else 1

/-- The form on the bonds of `Z`, and `0` at the other bonds. -/
def edgeA (S : SeqDom) (Z : Set (Tor (ellT S.L S.mT))) (A' : Form1 N (SequenceAverages.N0 S)) : Form1 N (SequenceAverages.N0 S) :=
  fun μ x => if x ∈ bondsOf (RetainedSmallField.fineSet S Z) μ then A' μ x else 0

/-- The form on the interior bonds of `Z`, and `0` at the other bonds. -/
def edgeP (S : SeqDom) (Z : Set (Tor (ellT S.L S.mT))) (p : Form1 N (SequenceAverages.N0 S)) : Form1 N (SequenceAverages.N0 S) :=
  fun μ x => if IsInteriorBond S (RetainedSmallField.fineSet S Z) μ x then p μ x else 0

variable {Z : Set (Tor (ellT S.L S.mT))} {Ub U : Config N (SequenceAverages.N0 S)} {J A' p : Form1 N (SequenceAverages.N0 S)}
  {K : Form2 N (SequenceAverages.N0 S)} {ψ : Form0 N (SequenceAverages.N0 S)}

omit [NeZero N] in
theorem edgeU_of_mem {μ : Fin 4} {x : Site (SequenceAverages.N0 S)} (hx : x ∈ bondsOf (RetainedSmallField.fineSet S Z) μ) : edgeU S Z U μ x = U μ x := ite_eq_left hx

omit [NeZero N] in
theorem edgeA_of_mem {μ : Fin 4} {x : Site (SequenceAverages.N0 S)} (hx : x ∈ bondsOf (RetainedSmallField.fineSet S Z) μ) : edgeA S Z A' μ x = A' μ x := ite_eq_left hx

/-- The gauge field which is trivial off `Z` has values in `G`. -/
theorem edgeU_mem (hU : ∀ μ x, U μ x ∈ G.carrier) (μ : Fin 4) (x : Site (SequenceAverages.N0 S)) : edgeU S Z U μ x ∈ G.carrier := by
  unfold edgeU
  split_ifs
  · exact hU μ x
  · exact G.carrier.one_mem

variable {V : Config N (SequenceAverages.N0 S)}

/-- The covariant differences at the plaquettes of `Z` are those of the given fields. -/
theorem gradU_edge (hV : ∀ μ x, x ∈ bondsOf (RetainedSmallField.fineSet S Z) μ → V μ x = U μ x) {μ ν : Fin 4} {x : Site (SequenceAverages.N0 S)} (hP : PlaqIn (RetainedSmallField.fineSet S Z) μ ν x) :
    Transports.gradU (aC S) V (edgeA S Z A') (μ, ν) x = Transports.gradU (aC S) U A' (μ, ν) x := by
  show (aC S)⁻¹ • (Ad (V μ x) (edgeA S Z A' ν (x + unit _ μ)) - edgeA S Z A' ν x) = (aC S)⁻¹ • (Ad (U μ x) (A' ν (x + unit _ μ)) - A' ν x)
  rw [hV _ _ ⟨hP.1, hP.2.1⟩, edgeA_of_mem ⟨hP.2.1, hP.2.2.2⟩, edgeA_of_mem ⟨hP.1, hP.2.2.1⟩]

variable {βd CJ : ℝ} {j : ℕ} {d ρ₀ ρ₁ : ℕ → ℝ} {Ω : ℕ → Set (Tor (ellT S.L S.mT))}

/-- **The forms which are trivial off `Z` satisfy the explicit conditions** of the given fields, with every gauge field `V` which is that of the pair on the bonds of `Z`. -/
theorem ExplicitConditions.edge (hjk : j ≤ S.k) (h : ExplicitConditions S G βd Ω j Z d ρ₀ ρ₁ CJ Ub J U A' K ψ p)
    (hV : ∀ μ x, x ∈ bondsOf (RetainedSmallField.fineSet S Z) μ → V μ x = U μ x) (hVG : ∀ μ x, V μ x ∈ G.carrier) :
    ExplicitConditions S G βd Ω j Z d ρ₀ ρ₁ CJ Ub J V (edgeA S Z A') (restrK S Z K) (restrψ S Z ψ) (edgeP S Z p) where
  rep μ x hx := by rw [hV _ _ hx, edgeA_of_mem hx]; exact h.rep μ x hx
  real_mem := hVG
  pair_mem := h.pair_mem
  form_mem μ x hx := by rw [edgeA_of_mem hx]; exact h.form_mem μ x hx
  plaq_real i x hi μ ν hμ hP := by
    rw [plaq_congr_in (V := V) (W := U) hV hP]
    exact h.plaq_real i x hi μ ν hμ hP
  plaq_pair := h.plaq_pair
  form_sup i x hi μ hx := by rw [edgeA_of_mem hx]; exact h.form_sup i x hi μ hx
  form_grad i x hi μ ν hP := by rw [gradU_edge hV hP]; exact h.form_grad i x hi μ ν hP
  K_mem μ ν x hμ hP := by rw [← restrK_agree K μ ν x hμ hP]; exact h.K_mem μ ν x hμ hP
  ψ_mem x hx := by rw [← restrψ_agree ψ x hx]; exact h.ψ_mem x hx
  p_mem μ x hx := by rw [show edgeP S Z p μ x = p μ x from ite_eq_left hx]; exact h.p_mem μ x hx
  K_skew μ ν x hμ hP := by
    rw [← restrK_agree K μ ν x hμ hP, ← restrK_agree K ν μ x (Ne.symm hμ) (RetainedSmallField.plaqIn_swap hP)]
    exact h.K_skew μ ν x hμ hP
  second μ x hx := by
    have h1 := Ds2_D0_interior (S := S) (U := U) (U' := V) hV hx (restrK S Z K) (restrψ S Z ψ)
    have h2 : Ds2 (aC S) U (restrK S Z K) μ x = Ds2 (aC S) U K μ x := Ds2_congr_stencil (fun _ _ => rfl) fun ν hν =>
      ⟨(restrK_agree K ν μ x hν (RetainedSmallField.plaqIn_swap (hx.2 ν hν).1)).symm, (restrK_agree K ν μ _ hν (RetainedSmallField.plaqIn_swap (hx.2 ν hν).2)).symm⟩
    have h3 : D0 (aC S) U (restrψ S Z ψ) μ x = D0 (aC S) U ψ μ x := by
      show Dfw (aC S) U μ (restrψ S Z ψ) x = Dfw (aC S) U μ ψ x
      unfold Dfw
      rw [← restrψ_agree ψ x hx.1.1, ← restrψ_agree ψ _ hx.1.2]
    rw [h1.1, h1.2, h2, h3, show edgeP S Z p μ x = p μ x from ite_eq_left hx]
    exact h.second μ x hx
  K_sup i x hi μ ν hμ hP := by rw [← restrK_agree K μ ν x hμ hP]; exact h.K_sup i x hi μ ν hμ hP
  K_holder i x hi μ ν x' γ hμ hb hx hd hγ := by
    obtain ⟨h1, h2⟩ := plaqIn_of_box (hi.le.trans hjk) hb hd
    rw [← restrK_agree K μ ν x hμ h1, ← restrK_agree K μ ν x' hμ h2, hol_of_pairBox S (squareOffsets_nonempty μ ν) (by simp [squareOffsets]) hγ
      (fourD1_lt S (hi.le.trans hjk) hd) hb (V := V) (V' := U) hV]
    exact h.K_holder i x hi μ ν x' γ hμ hb hx hd hγ
  ψ_sup i x hi hx := by rw [← restrψ_agree ψ x hx]; exact h.ψ_sup i x hi hx
  ψ_holder i x hi x' γ hb hx hd hγ := by
    have h1 := mem_of_box (hi.le.trans hjk) siteOffsets_nonempty (o := 0) (by simp [siteOffsets]) hb hd
    rw [cast_zero_offset, cast_zero_offset] at h1
    rw [← restrψ_agree ψ x h1.1, ← restrψ_agree ψ x' h1.2, hol_of_pairBox S siteOffsets_nonempty (by simp [siteOffsets]) hγ
      (fourD1_lt S (hi.le.trans hjk) hd) hb (V := V) (V' := U) hV]
    exact h.ψ_holder i x hi x' γ hb hx hd hγ
  p_sup i x hi μ hx := by rw [show edgeP S Z p μ x = p μ x from ite_eq_left hx]; exact h.p_sup i x hi μ hx

/-- **The forms which are trivial off `Z` represent the pair** with every gauge field `V` which is that of the pair on the bonds of `Z`, for a term whose set `Y ∩ W` lies in `Z`. -/
theorem ExplicitConditions.represents_edge {i : ℕ} (hjk : j ≤ S.k) (h : ExplicitConditions S G βd Ω j Z d ρ₀ ρ₁ CJ Ub J U A' K ψ p) (hG : G.LieInput)
    (hV : ∀ μ x, x ∈ bondsOf (RetainedSmallField.fineSet S Z) μ → V μ x = U μ x) (hVG : ∀ μ x, V μ x ∈ G.carrier) {Y W : Finset (Site (SequenceAverages.N0 S))} (hZ : ∀ x ∈ Y ∩ W, S.ef x ∈ Z) (hsm : ∀ μ x, x ∈ bondsOf (RetainedSmallField.fineSet S Z) μ → ‖aC S • A' μ x‖ < 1 / 1024)
    {t : BdArgs N (SequenceAverages.N0 S) i Y} (hU : ∀ b : bondsIn Y, b.1 ∈ bondsIn (Y ∩ W) → t.1.U b = Ub b.1.1 b.1.2)
    (hJ : ∀ b : bondsIn Y, b.1 ∈ bondsIn (Y ∩ W) → b.1 ∈ innerBondsIn (Y ∩ W) → t.1.J b = J b.1.1 b.1.2) :
    RepArgs.Represents G (aC S) W ⟨V, edgeA S Z A', restrK S Z K, restrψ S Z ψ, edgeP S Z p, t.2.1, t.2.2⟩ t := by
  have hE := h.edge hjk hV hVG
  have hbd : ∀ b : Fin 4 × Site (SequenceAverages.N0 S), b ∈ bondsIn (Y ∩ W) → b.2 ∈ bondsOf (RetainedSmallField.fineSet S Z) b.1 := fun b hb =>
    ⟨hZ _ (mem_bondsIn.1 hb).1, hZ _ (mem_bondsIn.1 hb).2⟩
  exact {
    U_mem := hE.real_mem
    A_mem := fun μ z => by
      by_cases hz : z ∈ bondsOf (RetainedSmallField.fineSet S Z) μ
      · exact hE.form_mem μ z hz
      · show edgeA S Z A' μ z ∈ G.lieC
        rw [show edgeA S Z A' μ z = 0 from ite_eq_right hz]
        exact (G.lieCSubmodule hG).zero_mem
    K_mem := fun μ ν z => by
      by_cases hz : μ ≠ ν ∧ PlaqIn (RetainedSmallField.fineSet S Z) μ ν z
      · exact hE.K_mem μ ν z hz.1 hz.2
      · show restrK S Z K μ ν z ∈ G.lieC
        rw [show restrK S Z K μ ν z = 0 from ite_eq_right hz]
        exact (G.lieCSubmodule hG).zero_mem
    ψ_mem := fun z => by
      by_cases hz : z ∈ RetainedSmallField.fineSet S Z
      · exact hE.ψ_mem z hz
      · show restrψ S Z ψ z ∈ G.lieC
        rw [show restrψ S Z ψ z = 0 from ite_eq_right hz]
        exact (G.lieCSubmodule hG).zero_mem
    p_mem := fun μ z => by
      by_cases hz : IsInteriorBond S (RetainedSmallField.fineSet S Z) μ z
      · exact hE.p_mem μ z hz
      · show edgeP S Z p μ z ∈ G.lieC
        rw [show edgeP S Z p μ z = 0 from ite_eq_right hz]
        exact (G.lieCSubmodule hG).zero_mem
    skew := fun μ ν z => by
      by_cases hz : μ ≠ ν ∧ PlaqIn (RetainedSmallField.fineSet S Z) μ ν z
      · exact hE.K_skew μ ν z hz.1 hz.2
      · show restrK S Z K ν μ z = -restrK S Z K μ ν z
        rw [show restrK S Z K μ ν z = 0 from ite_eq_right hz,
          show restrK S Z K ν μ z = 0 from ite_eq_right fun h' => hz ⟨Ne.symm h'.1, RetainedSmallField.plaqIn_swap h'.2⟩, neg_zero]
    small := fun b hb => by
      show ‖aC S • edgeA S Z A' b.1 b.2‖ < 1 / 1024
      rw [edgeA_of_mem (hbd b hb)]
      exact hsm b.1 b.2 (hbd b hb)
    eq_U := fun b hb => by
      refine (hU b hb).trans ((hE.rep b.1.1 b.1.2 (hbd _ hb)).trans ?_)
      show expU ((Complex.I * aC S) • _) * _ = expU (Complex.I • (aC S • _)) * _
      rw [mul_smul]
    eq_J := fun b hb hb' => by
      exact (hJ b hb hb').trans (hE.second b.1.1 b.1.2 (WalkFamilies.isInteriorBond_mono (fun x hx => hZ x hx) (isInteriorBond_of_mem hb')))
    eq_r := rfl
    eq_h := rfl }

end CoreLean.WilsonLoop

end
