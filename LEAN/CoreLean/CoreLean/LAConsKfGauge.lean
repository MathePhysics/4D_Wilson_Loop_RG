module

public import CoreLean.LAKBounds
public import CoreLean.DT4b
public import CoreLean.LAOldConstituents

@[expose] public section

/-! # The functions of the constituents at a gauge transform

BALABAN_CORE.tex, proof of `prop:localised-action`(ii), the invariance of the third term: "the third by the covariance of
`𝔟` and `𝓗°` and the invariance of `𝖪_𝔠`". The functions `𝖪_𝔠` of the constituents of the first two kinds at the
transformed pair, at the transformed field `Ad_kH`, are those at the pair at `H`, for `H` with values in `𝔤^c` and a property `P` under which the functions of the first kind are invariant: the
projection onto `𝔤^c` fixes `H` and `Ad_kH` (`formProj_of_mem`); a function of the first kind reads the restriction of
the pair to the domain `X` of its old term, which is transformed (`hX`), and is invariant there (`hXd`, an instance of
`KDirect_gauge`); one of the second kind reads the configuration on the bonds of the cube `X'` of its term, both of whose
ends lie in `X'` (`KAction_congr_U_in`: the weight `h^{(j)}_z` vanishes off the sites `x` whose plaquettes `x, x + e_μ,
x + e_ν, x + e_μ + e_ν`, `μ < ν`, lie in `X'`, `corner_mem_cubeX`), which is transformed there (`hU`), and is invariant
(`KAction_gauge`). The restriction of a transformed pair is the transform of the restriction
(`restrictPairTo_gaugePair`).
* `KAction_congr_U_in`, `restrictPairTo_gaugePair`, `consKfP_gauge`. -/

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace RetainedSmallField

open Lattices SeqDom SequenceAverages SequenceIndex SequenceOperators LatticePaths PairConcrete MultiscaleAverages
  RetainedVariational

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

omit [NeZero N] in
/-- **The function of an action term reads the configuration on the bonds of its cube.** -/
theorem KAction_congr_U_in {S : SeqDom} {n : ℕ} (β : ℝ) (φ : Site (SequenceAverages.N0 S) → ℝ) (j : ℕ)
    (z : Site (SequenceAverages.N0 S)) (i : GIdx S n) {U U' : Config N (SequenceAverages.N0 S)}
    (hUU : ∀ μ y, y ∈ DirectAction.cubeX S.L j z → y + unit _ μ ∈ DirectAction.cubeX S.L j z → U μ y = U' μ y)
    (H : Form1 N (SequenceAverages.N0 S)) :
    KAction β φ j z i U H = KAction β φ j z i U' H := by
  unfold KAction DirectAction.Da
  refine congrArg (fun r : ℂ => -(β : ℂ) * r) (intervalIntegral.integral_congr fun t _ => ?_)
  have hV : ∀ τ : ℂ, ∀ ρ y, y ∈ DirectAction.cubeX S.L j z → y + unit _ ρ ∈ DirectAction.cubeX S.L j z →
      expMul ((a0 S : ℝ) : ℂ) (DirectAction.zform (t : ℂ) τ (zetaSite i) H) U ρ y =
        expMul ((a0 S : ℝ) : ℂ) (DirectAction.zform (t : ℂ) τ (zetaSite i) H) U' ρ y := fun τ ρ y hy hy' => by
    simp only [expMul, hUU ρ y hy hy']
  have hf : (fun τ : ℂ => actionW (fun x => φ x * hBase S.L j z x)
      (expMul ((a0 S : ℝ) : ℂ) (DirectAction.zform (t : ℂ) τ (zetaSite i) H) U)) =
      fun τ : ℂ => actionW (fun x => φ x * hBase S.L j z x)
        (expMul ((a0 S : ℝ) : ℂ) (DirectAction.zform (t : ℂ) τ (zetaSite i) H) U') := by
    funext τ
    unfold actionW
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    by_cases hμν : μ < ν
    · by_cases hx : hBase S.L j z x = 0
      · simp [hx]
      · -- the four corners of the plaquette lie in the cube
        have h0 := corner_mem_cubeX S.Lpos hx (d := 0) fun κ => by rw [Pi.zero_apply, Blocks.cd_zero]; omega
        rw [add_zero] at h0
        have hμ := corner_mem_cubeX S.Lpos hx (DirectAction.cd_unit_le' μ)
        have hν := corner_mem_cubeX S.Lpos hx (DirectAction.cd_unit_le' ν)
        have hd : ∀ κ, Blocks.cd ((unit (SequenceAverages.N0 S) μ + unit (SequenceAverages.N0 S) ν) κ) ≤ 1 := fun κ => by
          rw [Pi.add_apply]
          by_cases hκ : κ = μ
          · subst hκ
            rw [show unit (SequenceAverages.N0 S) ν κ = 0 from Pi.single_eq_of_ne (ne_of_lt hμν) _, add_zero]
            exact DirectAction.cd_unit_le' _ _
          · rw [show unit (SequenceAverages.N0 S) μ κ = 0 from Pi.single_eq_of_ne hκ _, zero_add]
            exact DirectAction.cd_unit_le' _ _
        have hμν' := corner_mem_cubeX S.Lpos hx hd
        have h1 : x + unit _ μ + unit _ ν ∈ DirectAction.cubeX S.L j z := by rwa [add_assoc]
        have h2 : x + unit _ ν + unit _ μ ∈ DirectAction.cubeX S.L j z := by rwa [add_assoc, add_comm (unit _ ν)]
        simp only [hμν, ↓reduceIte, actionTerm, plaq_eq, hV τ μ x h0 hμ, hV τ ν x h0 hν, hV τ ν _ hμ h1, hV τ μ _ hν h2]
    · simp only [hμν, ↓reduceIte]
  rw [hf]

omit [NeZero N] in
/-- **The restriction of a transformed pair is the transform of the restriction.** -/
theorem restrictPairTo_gaugePair {S : SeqDom} {X Z : Set (Tor (ellT S.L S.mT))} (hXZ : X ⊆ Z)
    (q : PairOn (N := N) S Z) (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) :
    restrictPairTo S Z X (gaugePair S u q) = gaugePair S u (restrictPairTo S Z X q) := by
  have hb : ∀ b : XBonds S X, b.val ∈ supportBondSet S (fineSet S Z) := fun b => bond_mem_of_subset (S := S) hXZ b
  have hc : ∀ b : XBonds S X, pairConfig S (restrictPairTo S Z X q) b.val.1 b.val.2 = pairConfig S q b.val.1 b.val.2 :=
    fun b => by
      show supportedConfigValue S (fineSet S X) (restrictSupport S (fineSet S X) (pairConfig S q)) b.val.1 b.val.2 = _
      unfold supportedConfigValue
      simp only [b.2, ↓reduceDIte]
      rfl
  refine Prod.ext (funext fun b => ?_) (funext fun b => ?_)
  · show pairConfig S (gaugePair S u q) b.val.1 b.val.2 =
      ((pairConfig S (restrictPairTo S Z X q)).gauge u) b.val.1 b.val.2
    rw [pairConfig_gaugePair (S := S) q u (hb b)]
    simp only [Config.gauge, hc b]
  · show formValue S Z (gaugePair S u q).2 b.val.1 b.val.2 =
      AdF1 u (formValue S X (restrictPairTo S Z X q).2) b.val.1 b.val.2
    simp only [AdF1, formValue, hb b, b.2, ↓reduceDIte]
    rfl

/-- **The functions of the constituents of the first two kinds at a gauge transform** (see the module
documentation). -/
theorem consKfP_gauge {S : SeqDom} {n : ℕ} (hG : G.LieInput) (hle : G.carrier ≤ G.complexified)
    (Q : PairSetting hG S) (OD : OldTermData S n)
    (E : ℕ → TermFamily (N := N) S) (β : ℕ → ℝ)
    (cZ : ∀ (τ : OldTerm S) (hj : τ.scale ≤ S.k), ZoneChart S Q (box S n τ) τ.scale hj)
    (qX qX' : ∀ X : Set (Tor (ellT S.L S.mT)), PairOn (N := N) S X) (Uc Uc' : Config N (SequenceAverages.N0 S))
    (hc : ∀ (m : Fin (n + 1)) (_ : {k : Fin 4 → Fin (StepCubes.stepQ S m) // IsGood S m k}), Form1 N (SequenceAverages.N0 S))
    (Θc : ∀ (m : Fin (n + 1)) (_ : {k : Fin 4 → Fin (StepCubes.stepQ S m) // IsGood S m k}),
      Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (k : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (hk : ∀ x, k x ∈ G.carrier) (i : ConsIdx S n)
    (hnc : ∀ m kk, i ≠ .inr ⟨m, kk⟩)
    (hX : ∀ j X z ii, i = .inl (.triple j X z, ii) → qX' X = gaugePair S k (qX X))
    (P : Form1 N (SequenceAverages.N0 S) → Prop)
    (hXd : ∀ j X z ii, i = .inl (.triple j X z, ii) → ∀ H : Form1 N (SequenceAverages.N0 S),
      (∀ μ x, H μ x ∈ G.lieC) → P H →
      KDirect (n := n) hG (E j) z ii (gaugePair S k (qX X)) (AdF1 k H) = KDirect (n := n) hG (E j) z ii (qX X) H)
    (hU : ∀ j z ii, i = .inl (.pair j z, ii) → ∀ μ y, y ∈ DirectAction.cubeX S.L j z →
      y + unit _ μ ∈ DirectAction.cubeX S.L j z → Uc' μ y = (Uc.gauge k) μ y) :
    ∀ H : Form1 N (SequenceAverages.N0 S), (∀ μ x, H μ x ∈ G.lieC) → P H →
      consKfP hG Q OD E β cZ qX' Uc' hc Θc i (AdF1 k H) = consKfP hG Q OD E β cZ qX Uc hc Θc i H := by
  intro H hH hPH
  have hkH : ∀ μ x, AdF1 k H μ x ∈ G.lieC := fun μ x => GaugeGroup.Ad_mem_lieC hG (hle (hk x)) (hH μ x)
  rcases i with ⟨⟨j, X, z⟩ | ⟨j, z⟩, ii⟩ | ⟨m, kk⟩
  · show KDirect (n := n) hG (E j) z ii (qX' X) (formProj hG (AdF1 k H)) =
      KDirect (n := n) hG (E j) z ii (qX X) (formProj hG H)
    rw [formProj_of_mem hG hkH, formProj_of_mem hG hH, hX j X z ii rfl]
    exact hXd j X z ii rfl H hH hPH
  · show KAction (β j) (OD.φ j) j z ii Uc' (AdF1 k H) = KAction (β j) (OD.φ j) j z ii Uc H
    rw [KAction_congr_U_in (β j) (OD.φ j) j z ii (hU j z ii rfl) (AdF1 k H)]
    exact KAction_gauge (β j) (OD.φ j) j z ii Uc H k
  · exact absurd rfl (hnc m kk)

end RetainedSmallField
end CoreLean
