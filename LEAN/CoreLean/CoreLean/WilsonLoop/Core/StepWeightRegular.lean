module

public import CoreLean.WilsonLoop.Core.ComponentRegion
public import CoreLean.WilsonLoop.Core.WeightFormRegular
public import CoreLean.WilsonLoop.Core.WeightLowerHolds

/-!
# The weight of a component of a step at a gauge field

Core, `BALABAN_CORE.tex`, `def:component-weight`(v): the form `𝔨_𝒳(V)` at a gauge field `V` in the place of the background. With the transformation `u` which takes `V` to the axial gauge of the new sequence, it is the form of the configurations `U_ι(V^u)` at the function `Ad_u A`, `eq:covariant-weight`.
The kernels (K5) of `def:left-behind` are these forms at the third configuration of the body.

* `ActStep.walkValue_eq_weightForm`: the value of the form of one component as the sum over the walks.
* `CoreTerm.compWeightFormAt`: the form `⟨A_𝒳, 𝔨_𝒳(V) A_𝒳⟩`.
* `MinimiserConstants.exists_compWeightFormAt_lower`: the lower bound `½γ₀ Σ_b |A(b)|²` at every gauge field which is regular near the component (the proof of `prop:lumped-real`, (K5)).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WalkFamilies.ActStep

open Lattices SeqDom SequenceAverages SequenceIndex WalkBridge WalkLocal PartitionUnity MultiscaleAverages
  RetainedGauge RetainedUnit SequenceOperators CompressedInverse ConcretePairing RetainedSmallField
open CoreLean.WilsonLoop

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {rM : ℝ} {F : ActNums} {S : SeqDom} {n : ℕ} {hj : n + 1 ≤ S.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {γ CD : ℝ} {ΩD : Set (Tor (ellT S.L S.mT))} [Fact (S.IsWide ΩD)]
  (A : ActStep hG rM F hj hmw hC ΩD γ CD) {Sb : Set (Bd S n)} {κc : Type*} {comp : LBond (walkSeq S n mw hmw hC) → κc} {Yc : κc → Set (Site (SequenceAverages.N0 (walkSeq S n mw hmw hC)))}

/-- **The value of the form of one component** at a function on its bonds is the sum over the walks (Core, `def:component-weight`(iv)), if the quadruples of the walks which stay near the component are the admissible quadruples of the fields. -/
theorem walkValue_eq_weightForm (hγr : 0 ≤ F.γr) (hSb : Sb ⊆ bStarO S n) {X : κc} {V : A.outerI Sb → GField G (SequenceAverages.N0 (walkSeq S n mw hmw hC))} {Ψ : A.outerI Sb → Quad (walkSeq S n mw hmw hC) N}
    (hΨ : ∀ ι, (A.outerω Sb ι).X ⊆ Yc X → Ψ ι = fieldQuad hG (V ι) ∧ Admissible A.hD F.RW (F.dom G γ (T := walkSeq S n mw hmw hC) n (hM := A.hM) (hR := A.hR)) (A.outerω Sb ι).X (Ψ ι))
    {f : LBond (walkSeq S n mw hmw hC) → Matrix (Fin N) (Fin N) ℂ} (hf : ∀ c, comp c ≠ X → f c = 0) : A.walkValue comp Yc hγr hSb X V f = (A.weightForm Sb comp Yc Ψ f).re := by
  have h0 : ∀ ι, A.stayTerm Sb comp Yc X V ι = A.stayK Sb comp Yc X ι (Ψ ι) := fun ι => by
    unfold stayTerm
    by_cases h : (A.outerω Sb ι).X ⊆ Yc X
    · obtain ⟨h1, h2⟩ := hΨ ι h
      rw [← h1, ite_eq_left h2]
    · rw [A.stayK_of_not_subset h, A.stayK_of_not_subset h, ite_self]
  unfold walkValue
  rw [walkForm_apply]
  refine congrArg Complex.re (sum_congr rfl fun c _ => ?_)
  by_cases hc : comp c = X
  · subst hc
    simp only [h0]
  · rw [hf c hc, zero_mul, zero_mul]

end WalkFamilies.ActStep

namespace WilsonLoop

open Cubes CubeGrid GaugeGroup GaugeGroup.LieSpace

namespace CoreTerm

open DensityTerm.ComponentForm HistoryTests WalkFamilies WalkLocal ActStep RetainedUnit SequenceIndex
open Lattices SeqDom MultiscaleAverages RetainedSmallField

variable {N : ℕ} {C : CubeSystem} {G : GaugeGroup N} [CompactSpace G.carrier] [NeZero N] {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G}
  {f : t.ComponentForm} {r : ℝ} {L : ℕ} {O : OldTestsConstants} {K : MinimiserConstants G r L} {hr : G.IsLogRadius r}
  {hG : G.LieInput} {eMc : ℕ} {hk : n < C.k} {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {Ω : t.label.newRegions hk}
  {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx} {rM : ℝ} {F : ActNums} {hj : n + 1 ≤ (refStep T Ω R Λ).seqDom.k}
  {mw : ℕ} {hmw : mw ≤ (oldSeq (refStep T Ω R Λ).seqDom n).mM} {hC : RetainedBaseCells (oldSeq (refStep T Ω R Λ).seqDom n) mw} {γ CD : ℝ}
  {ΩD : Set (Tor (ellT (refStep T Ω R Λ).seqDom.L (refStep T Ω R Λ).seqDom.mT))} [Fact ((refStep T Ω R Λ).seqDom.IsWide ΩD)]
  (A₀ : ActStep (refStep T Ω R Λ).P.hG rM F hj hmw hC ΩD γ CD) (hγr : 0 ≤ F.γr)
  (hSb : (refStep T Ω R Λ).innerSet Λ ⊆ bStarO (refStep T Ω R Λ).seqDom n)

variable (T Ω R Λ) in
/-- The transformation which takes a gauge field to the axial gauge of the new sequence of the step. -/
def stepAxialRep (V : GField G C.size) : GaugeTransform G.carrier C.size :=
  (stepLabel T Ω R Λ).toDomainSeq.axialRep T.minimiserSetting.boundaryParams.𝔱 T.minimiserSetting.boundaryParams.hr V

variable (T Ω R Λ) in
/-- The same transformation on the lattice of the walks, with values in the invertible matrices. -/
def stepAxialUnits (V : GField G C.size) (x : Site (SequenceAverages.N0 (refStep T Ω R Λ).seqDom)) : (Matrix (Fin N) (Fin N) ℂ)ˣ :=
  (stepAxialRep T Ω R Λ V (x.cast (stepLabel T Ω R Λ).toDomainSeq.size_eq_N0.symm) : (Matrix (Fin N) (Fin N) ℂ)ˣ)

/-- **The form `⟨A_𝒳, 𝔨_𝒳(V) A_𝒳⟩` of a component at a gauge field** (Core, `def:component-weight`(v), `eq:covariant-weight`), for the walks which stay in `𝒳_Ω^{[m]}`. -/
def compWeightFormAt (m : ℕ) (X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx) (V : GField G C.size)
    (A : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG) : ℝ :=
  A₀.walkValue (outerComp T Ω R Λ) (outerRegion T Ω R Λ m) hγr hSb X (walkGFields A₀ (V.gauge (stepAxialRep T Ω R Λ V)))
    ((dataKind (walkSeq (refStep T Ω R Λ).seqDom n mw hmw hC)).act (stepAxialUnits T Ω R Λ V) (outerData A₀ A))

variable (T Ω R Λ) in
/-- The neighbourhood `𝒳_Ω^{[m]}` of a component, as a set of sites of the fine lattice. -/
def compZone (m : ℕ) (X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx) : Finset (Site C.size) :=
  (C.pi (n + 1) hk).unionSites (Cubes.enlargeIter m ((refStep T Ω R Λ).compCubes (Label.compCubes (.ofCascade Ω R Λ) T.hLR X)))

/-- The neighbourhood of a component lies in `Ω_n`. -/
theorem compZone_subset {m : ℕ} (hm : m + 1 ≤ C.R (n + 1)) (X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx) :
    compZone T Ω R Λ m X ⊆ (stepLabel T Ω R Λ).toDomainSeq.Ω n := by
  classical
  intro z hz
  obtain ⟨c', hc', hcz⟩ := Cubes.mem_enlargeIter.1 (mem_unionSites.1 hz)
  obtain ⟨-, w, hw, -, rfl⟩ := Finset.mem_filter.1 hc'
  have h1 := dinf_lt_of_near hcz
  rw [C.pi_side] at h1
  have h2 : (m + 1) * (C.M * C.L ^ (n + 1)) ≤ 1 * (C.r (n + 1) hk).side := (Nat.mul_le_mul_right _ hm).trans_eq (by rw [C.r_side]; ring)
  have h3 : z ∈ (C.r (n + 1) hk).unionSites (Cubes.enlarge (Ω : Finset _)) :=
    mem_unionSites.2 (Cubes.mem_enlarge.2 ⟨_, mem_unionSites.1 hw, near_of_dinf_le_mul_side (h1.le.trans h2)⟩)
  obtain ⟨P, -, Q, -, h9⟩ := Label.mem_newRegions.1 Ω.2
  rw [← h9] at h3
  rw [show (stepLabel T Ω R Λ).toDomainSeq.Ω n = t.label.Ω n from t.label.step_Ω_of_ne _ T.hLR (by omega)]
  exact t.label.Λ_subset_Ω n (t.label.unionSites_enlarge_newΩ_subset_Λ hk h3)

/-- **The lower bound of the weights at a regular gauge field** (Core, the proof of `prop:lumped-real`, the kernels (K5): "each kernel in (K5) is at least `γ₀/2`"). Let `V` be a gauge field which is regular with the constant `α` on the neighbourhood `𝒳_Ω^{[m+2]}` of a component `𝒳` of a step. For `M` large and then `α` small,
`⟨A_𝒳, 𝔨_𝒳(V) A_𝒳⟩ ≥ ½γ₀ Σ_b |A(b)|²`, the sum over the outer bonds of the component. -/
theorem _root_.CoreLean.WilsonLoop.MinimiserConstants.exists_compWeightFormAt_lower {N : ℕ} [NeZero N] {G : GaugeGroup N} [CompactSpace G.carrier] [ConnectedSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (hG : G.LieInput) (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set (Matrix (Fin N) (Fin N) ℂ)ˣ)) (L : ℕ) (hL28 : 28 ≤ L) (hLo : Odd L) (R₀ : SeqDom) (hR₀ : R₀.L = L) {rM : ℝ} (hrM : 0 < rM) :
    ∃ γ₀ > 0, ∀ F : ActNums, ∀ hγr : 0 ≤ F.γr, 0 < F.aw → 0 < F.cGam' → F.cGam' ≤ F.cGam → F.cGam ≤ F.cE → F.cE ≤ F.ccube → F.ccube ≤ 1 / 48 → 0 < F.β → F.β < 1 →
    ∃ mw₁ : ℕ, ∀ mw : ℕ, mw₁ ≤ mw → ∀ CD : ℝ, ∀ K : MinimiserConstants G r L, K.IsMinimalOrbit hr hG → ∃ eMc₀ : ℕ, ∀ eMc : ℕ, eMc₀ ≤ eMc →
    ∃ e₀ : ℕ, ∀ e : ℕ, e₀ ≤ e → ∀ γ : ℝ, 0 < γ → ∃ c₁ > 0,
    ∀ {C : CubeSystem} {n : ℕ} {t : CoreTerm C G n} {c : DensityConstants C G} {O : OldTestsConstants} {hk : n < C.k} {T : c.historyTests.StepIdentitySetting O K hr hG eMc t.label hk} {Ω : t.label.newRegions hk}
      {R : Finset (C.s (n + 1) hk).Idx} {Λ : Finset (C.r (n + 1) hk).Idx}, C.eM = e →
      T.minimiserSetting.boundaryParams.𝔱 = TransportRule.mean C.toScales T.minimiserSetting.boundaryParams.hr T.minimiserSetting.boundaryParams.hG →
      10 * (refStep T Ω R Λ).seqDom.L ^ (refStep T Ω R Λ).seqDom.mM < (refStep T Ω R Λ).seqDom.L ^ (refStep T Ω R Λ).seqDom.mT →
    ∀ {hj : n + 1 ≤ (refStep T Ω R Λ).seqDom.k} {hmw : mw ≤ (oldSeq (refStep T Ω R Λ).seqDom n).mM} {hC : RetainedBaseCells (oldSeq (refStep T Ω R Λ).seqDom n) mw}
      {ΩD : Set (Tor (ellT (refStep T Ω R Λ).seqDom.L (refStep T Ω R Λ).seqDom.mT))} [Fact ((refStep T Ω R Λ).seqDom.IsWide ΩD)] (A₀ : ActStep (refStep T Ω R Λ).P.hG rM F hj hmw hC ΩD γ CD) {r' : ℝ}, 0 < r' →
      (∀ W : (Matrix (Fin N) (Fin N) ℂ)ˣ, W ∈ G.carrier → ‖(W : Matrix (Fin N) (Fin N) ℂ) - 1‖ ≤ r' → (1 / Complex.I : ℂ) • LogM (W : Matrix (Fin N) (Fin N) ℂ) ∈ G.lie) →
      rM ≤ r' / (16 * Lr (SequenceAverages.hS (refStep T Ω R Λ).seqDom)) →
    ∀ (hSb : (refStep T Ω R Λ).innerSet Λ ⊆ bStarO (refStep T Ω R Λ).seqDom n), (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).newΛ = Λ → Λ ⊆ Cubes.shrink 1 (Ω : Finset _) →
    ∀ {m : ℕ}, 1 ≤ m → m + 3 ≤ C.R (n + 1) → ∀ {V : GField G C.size} {α : ℝ}, 0 < α → α ≤ c₁ → ∀ {X : Finset (C.pi (n + 1) (stepLabel T Ω R Λ).ord_le).Idx},
      SupportField.restrict (compZone T Ω R Λ (m + 2) X) V ∈ regularFields (stepLabel T Ω R Λ).toDomainSeq (compZone T Ω R Λ (m + 2) X) (refStep T Ω R Λ).P.hG α →
    ∀ A : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG,
      1 / 2 * γ₀ * outerMass T Ω R Λ X A ≤ compWeightFormAt A₀ hγr hSb m X V A := by
  obtain ⟨γ₀, hγ₀, H⟩ := MinimiserConstants.exists_weightForm_lower hr hG hGc hconn L hL28 hLo R₀ hR₀ hrM
  refine ⟨γ₀, hγ₀, fun F hγr haw hc0 hc1 hc2 hc3 hc48 hβ hβ1 => ?_⟩
  obtain ⟨mw₁, H⟩ := H F hγr haw hc0 hc1 hc2 hc3 hc48 hβ hβ1
  refine ⟨mw₁, fun mw hmw₁ CD K hK => ?_⟩
  obtain ⟨eMc₀, H⟩ := H mw hmw₁ CD K hK
  refine ⟨eMc₀, fun eMc heMc => ?_⟩
  obtain ⟨e₀, H⟩ := H eMc heMc
  refine ⟨e₀, fun e he γ hγ => ?_⟩
  obtain ⟨c₁, hc₁, H⟩ := H e he γ hγ
  refine ⟨c₁, hc₁, ?_⟩
  intro C n t c O hk T Ω R Λ heq hPt hmT hj hmw hC ΩD _ A₀ r' hr' hlog hrM' hSb hΛ hΛ1 m hm hmR V α hα hαc X hreg A
  subst heq
  have hs := T.minimiserSetting
  have hL28' : 28 ≤ C.L := hs.L_eq.symm ▸ hL28
  obtain ⟨u, hu⟩ : ∃ u, u = stepAxialRep T Ω R Λ V := ⟨_, rfl⟩
  have huG : ∀ x, stepAxialUnits T Ω R Λ V x ∈ G.carrier := fun x => (stepAxialRep T Ω R Λ V _).2
  -- the outer variable on the bonds of `X`
  obtain ⟨A', hA'⟩ : ∃ A' : (Label.StepChoice.ofCascade (ℓ := t.label) Ω R Λ).outerBonds Λ → LieSpace c.historyTests.cubeTest.hG, A' = fun u ↦ if stepComp T Ω R Λ (.inr (.inr u)) = X then A u else 0 := ⟨_, rfl⟩
  have hAX : ∀ u, stepComp T Ω R Λ (.inr (.inr u)) = X → A u = A' u := fun u hu ↦ by rw [hA']; exact (ite_eq_left hu).symm
  have hA0 : ∀ c', outerComp T Ω R Λ c' ≠ X → outerData A₀ A' c' = 0 := fun c' hc' => by
    by_cases h3 : ∃ u, key (refStep T Ω R Λ).seqDom n (outerBd T Ω R Λ u) = c'.1
    · obtain ⟨u, hu⟩ := h3
      refine (A₀.dataOf_of_key _ A' hu).trans ?_
      have h4 : A' u = 0 := by rw [hA']; exact ite_eq_right fun h5 => hc' ((outerComp_of_key hu).trans h5)
      rw [h4, map_zero]
    · exact A₀.dataOf_of_forall_ne _ A' fun u hu ↦ h3 ⟨u, hu⟩
  have h3 := (mem_realOn (refStep T Ω R Λ).P.hG).1 (A₀.dataOf_mem (refStep_size_eq T Ω R Λ) A')
  have hbO := HistoryTests.BoundaryChangeStep.bondsOf_outerBonds (S := refStep T Ω R Λ) (Λ := Λ)
  have h4 : ∀ c' ∉ A₀.outerSet ((refStep T Ω R Λ).innerSet Λ), outerData A₀ A' c' = 0 := fun c' hc' => by
    have h5 := h3.1
    rw [hbO] at h5
    refine (congrFun h5 c').symm.trans ((restr_apply _ _ _).trans (ite_eq_right hc'))
  obtain ⟨g, hg⟩ : ∃ g, g = (dataKind (walkSeq (refStep T Ω R Λ).seqDom n mw hmw hC)).act (stepAxialUnits T Ω R Λ V) (outerData A₀ A') := ⟨_, rfl⟩
  have hgc : ∀ c', g c' = Ad (stepAxialUnits T Ω R Λ V (WalkFamilies.cm (S := walkSeq (refStep T Ω R Λ).seqDom n mw hmw hC) c')) (outerData A₀ A' c') := fun c' => by rw [hg]; rfl
  have hAd₀ (W : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Ad W (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by simp only [Ad, mul_zero, zero_mul]
  -- the squares
  have hAdsq : ∀ (W : (Matrix (Fin N) (Fin N) ℂ)ˣ) (_ : W ∈ G.carrier) (Z : Matrix (Fin N) (Fin N) ℂ), hs2 (Ad W Z) = hs2 Z := fun W hW Z => by rw [← hs_sq, ← hs_sq, GaugeGroup.hs_Ad hW]
  have h2 : ∑ b, hs2 (g b) = outerMass T Ω R Λ X A := by
    refine (Finset.sum_congr rfl fun b _ => (congrArg hs2 (hgc b)).trans (hAdsq _ (huG _) _)).trans ?_
    refine (A₀.sum_hs2_dataOf (refStep_size_eq T Ω R Λ) (hbO.subset.trans Set.sdiff_subset) A').trans ?_
    rw [outerMass, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hu : stepComp T Ω R Λ (.inr (.inr u)) = X
    · rw [ite_eq_left hu, hAX u hu]
    · rw [ite_eq_right hu, hA']
      simp only [ite_eq_right hu, norm_zero]
      norm_num
  -- the geometry of the component
  have hZ := compZone_subset (T := T) (Ω := Ω) (R := R) (Λ := Λ) (m := m + 2) (by omega) X
  have hside : (C.pi (n + 1) hk).side = C.L * C.L ^ (C.eM + n) := by rw [C.pi_side, CubeSystem.M, pow_succ, pow_add]; ring
  have hT28 : 28 * C.L ^ (C.eM + n) ≤ (C.pi (n + 1) hk).side := by rw [hside]; exact Nat.mul_le_mul_right _ hL28'
  have hTn : C.L ^ n ≤ C.L ^ (C.eM + n) := Nat.pow_le_pow_right C.L_pos (by omega)
  have hnear : ∀ c', outerComp T Ω R Λ c' = X → c' ∈ A₀.outerSet ((refStep T Ω R Λ).innerSet Λ) → ∀ (q : ℕ) (x : Site C.size),
      Blocks.dinf (WalkFamilies.cm c') (x.cast (stepLabel T Ω R Λ).toDomainSeq.size_eq_N0) + C.L ^ n ≤ q * (C.pi (n + 1) hk).side → x ∈ compZone T Ω R Λ q X := fun c' hcX hc' q x hx => by
    classical
    obtain ⟨h5, h6, h7⟩ := (refStep T Ω R Λ).outerEnd_spec hΛ1 hc'
    obtain ⟨p, hp⟩ := Site.cast_surjective (stepLabel T Ω R Λ).toDomainSeq.size_eq_N0 (WalkFamilies.cm (S := walkSeq (refStep T Ω R Λ).seqDom n mw hmw hC) c')
    have h8 : Blocks.dinf p x + C.L ^ n ≤ q * (C.pi (n + 1) hk).side := by
      refine le_trans (le_of_eq ?_) hx
      congr 1
      exact (Blocks.dinf_cast (stepLabel T Ω R Λ).toDomainSeq.size_eq_N0 p x).symm.trans (congrArg (fun y => Blocks.dinf y (x.cast (stepLabel T Ω R Λ).toDomainSeq.size_eq_N0)) hp)
    have h9 : Blocks.dinf p ((refStep T Ω R Λ).outerEnd Λ c') ≤ C.L ^ n := by
      refine le_trans (le_of_eq ?_) h7
      exact congrArg (fun y => Blocks.dinf y ((refStep T Ω R Λ).outerEnd Λ c')) ((Site.cast_symm_cast _ p).symm.trans (congrArg (fun y => Site.cast (stepLabel T Ω R Λ).toDomainSeq.size_eq_N0.symm y) hp))
    have h10 := Blocks.dinf_triangle ((refStep T Ω R Λ).outerEnd Λ c') p x
    rw [Blocks.dinf_comm _ p] at h10
    refine mem_unionSites.2 (Cubes.mem_enlargeIter.2 ⟨(C.pi (n + 1) hk).cubeOf ((refStep T Ω R Λ).outerEnd Λ c'), ?_, near_of_dinf_le_mul_side (by omega)⟩)
    rw [← hcX, compCubes_outerComp hΛ hΛ1 hc']
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (refStep T Ω R Λ).outerEnd Λ c', h5, Cubes.self_mem_touchComponent (Finset.mem_compl.2 fun h11 => h6 (mem_unionSites.2 h11)), rfl⟩
  have hq₁ : 1 * (C.pi (n + 1) hk).side ≤ m * (C.pi (n + 1) hk).side := Nat.mul_le_mul_right _ hm
  have hq₂ : 3 * (C.pi (n + 1) hk).side ≤ (m + 2) * (C.pi (n + 1) hk).side := Nat.mul_le_mul_right _ (by omega)
  have hfar₂ (d : ℕ) (hd : d ≤ 40 * C.L ^ (C.eM + n)) : d + C.L ^ n ≤ (m + 2) * (C.pi (n + 1) hk).side := by omega
  have hfar₁ (d : ℕ) (hd : ¬12 * C.L ^ (C.eM + n) ≤ d) : d + C.L ^ n ≤ m * (C.pi (n + 1) hk).side := by omega
  -- the bound for the walks
  obtain ⟨hadm, hlow⟩ := H (S := C.toScales) hs.L_eq (stepLabel T Ω R Λ).toDomainSeq T.minimiserSetting.boundaryParams.toBoundaryNumbers (congrArg CubeTestParams.r hs.cubeTest_eq) (congrArg CubeTestParams.eMc hs.cubeTest_eq) hPt
    (congrArg CubeTestParams.M₁ hs.cubeTest_eq) (congrArg CubeTestParams.a₀v hs.cubeTest_eq) (congrArg CubeTestParams.a₁v hs.cubeTest_eq) hs.eM₁_le le_rfl (n := n) hk
    ((stepLabel T Ω R Λ).Ω_of_lt (n + 2) (by omega)) hmT (ΩD := ΩD) A₀ hr' hlog hrM' (C.eM_add_le hk) (V := V.gauge (stepAxialRep T Ω R Λ V)) hα hαc hSb
    (comp := outerComp T Ω R Λ) (Yc := outerRegion (hmw := hmw) (hC := hC) T Ω R Λ m) (X := X) hZ (gauge_mem_regularFields hreg _)
    (fun x _ l hl => (stepLabel T Ω R Λ).toDomainSeq.isAxialGauge_gauge_axialRep V x l hl)
    (fun ι hι => ((refStep T Ω R Λ).walkSupport_subset_compRegion hι (C.eM_add_le hk)).trans (unionSites_mono (Cubes.enlargeIter_mono_left (by omega) _)))
    (fun c' hcX hc' => ⟨fun x hx => hnear c' hcX hc' (m + 2) x (hfar₂ _ hx), fun x' hx' => by
      obtain ⟨x, rfl⟩ := Site.cast_surjective (stepLabel T Ω R Λ).toDomainSeq.size_eq_N0 x'
      by_contra h5
      exact hx' ⟨x, hnear c' hcX hc' m x (hfar₁ _ h5), rfl⟩⟩)
  rw [← h2]
  refine (hlow (f := g) (fun c' => ?_) (fun c' hc' => ?_) fun c' hc' => ?_).trans (le_of_eq ?_)
  · rw [hgc]
    exact G.Ad_mem_lie (huG _) (h3.2 c')
  · rw [hgc, hA0 c' hc', hAd₀]
  · rw [hgc, h4 c' hc', hAd₀]
  refine (A₀.walkValue_eq_weightForm hγr hSb (V := walkGFields A₀ (V.gauge (stepAxialRep T Ω R Λ V))) (Ψ := walkQuads A₀ (V.gauge (stepAxialRep T Ω R Λ V)))
    (fun ι hι => ⟨walkQuads_eq_fieldQuad A₀ _ ι, hadm ι hι⟩) fun c' hc' => by rw [hgc, hA0 c' hc', hAd₀]).symm.trans ?_
  refine A₀.walkValue_congr hγr hSb (fun _ _ => rfl) fun c' hc' => ?_
  rw [hgc]
  exact congrArg _ (outerData_congr A₀ (fun u hu => (hAX u hu).symm) c' hc')

end CoreTerm

end WilsonLoop

end CoreLean

end
