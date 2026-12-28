module

public import CoreLean.WilsonLoop.Core.UncutPair

/-!
# The holomorphy of the potentials of the uncut walks in the pair

Core, `lem:component-weight`(iv), proof, "The invariance" and "The admissibility": at a base field in the axial gauge the potential is holomorphic along every holomorphic family
of forms `(A', K, ψ, p)` of the pair and of outer fields, on an open set where the pair is admissible and the walks are uncut (`exists_uncutPot_pair_analytic`). A walk which
leaves the neighbourhood of the component does not enter, and the matrices `τ_x(𝐔)⁻¹w_ι(x)` are read on the set of the walk only (`uncutPot_congr`); so the data can be replaced
by constants wherever they are not known to be holomorphic.
-/

@[expose] public section

open Set
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open Lattices Blocks SeqDom SequenceAverages WalkBridge WalkLocal WalkFamilies RetainedUnit RetainedSmallField PairConcrete CubeGrid MultiscaleAverages DomainSeq

variable {N : ℕ} [NeZero N]

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **The holomorphy of the potentials of the uncut walks in the pair** (see the module documentation). -/
theorem exists_uncutPot_pair_analytic [ConnectedSpace G.carrier] (hr : G.IsLogRadius r) (hG : G.LieInput) (L : ℕ) (hL : 3 ≤ L) :
    ∃ c₂ : ℝ, 0 < c₂ ∧
    ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] (D : DomainSeq S e he R) (P : BoundaryNumbers G S e R),
      P.r = r → P.𝔱 = TransportRule.mean S P.hr P.hG → 2 ≤ e → ∀ {n : ℕ} (hn : n + 1 ≤ D.toSeqDom.k),
    ∀ {rM : ℝ} {f : ActNums} {mw : ℕ} {hmw : mw ≤ (oldSeq D.toSeqDom n).mM} {hC : RetainedBaseCells (oldSeq D.toSeqDom n) mw} {γ CD : ℝ}
      {ΩD : Set (Tor (ellT D.toSeqDom.L D.toSeqDom.mT))} [Fact (D.toSeqDom.IsWide ΩD)] (A : ActStep hG rM f hn hmw hC ΩD γ CD) (Sb : Set (Bd D.toSeqDom n)) {b : A.outerI Sb → ℝ}
      (_ : IsWalkFamily G (dataKind (walkSeq D.toSeqDom n mw hmw hC)) (dataKind (walkSeq D.toSeqDom n mw hmw hC))
        (f.dom G γ (T := walkSeq D.toSeqDom n mw hmw hC) n (hM := A.hM) (hR := A.hR)) (f.outerC (walkSeq D.toSeqDom n mw hmw hC) CD) 0 (f.δI / 2 / 2)
        (A.outerω Sb) b (A.outerK Sb))
      {κc : Type*} (comp : SequenceIndex.LBond (walkSeq D.toSeqDom n mw hmw hC) → κc) (Yc : κc → Set (Site (SequenceAverages.N0 D.toSeqDom)))
      (hg : e + n ≤ S.mT + S.k) {F : GField G S.size} {α : ℝ}, 0 < α → α ≤ c₂ →
      (∀ ι X, (A.outerω Sb ι).X ⊆ Yc X → let W := D.walkSupport hg (A.outerω Sb ι).X
        W ⊆ D.Ω n ∧ SupportField.restrict W F ∈ regularFields D W P.hG α ∧ ∀ x ∈ W, ∀ l < D.toDomSeq.sc x, P.𝔱.chainStep P.hr F l x = 1) →
    ∀ {c₁ C₂ : ℝ}, 0 < c₁ →
    ∀ {𝒜 : A.outerI Sb → (Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) → Form1 N (SequenceAverages.N0 D.toSeqDom)}
      {w : A.outerI Sb → (Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat) → Site (SequenceAverages.N0 D.toSeqDom) → GLN},
      (∀ ι X, (A.outerω Sb ι).X ⊆ Yc X → IsMovedMinimiser D P (D.walkSupport hg (A.outerω Sb ι).X) n hn F c₁ C₂ (𝒜 ι) (w ι)) →
    let F₀ : Config N (SequenceAverages.N0 D.toSeqDom) := F.toConfig.cast D.size_eq_N0
    let Φ : Form1 N (SequenceAverages.N0 D.toSeqDom) → Form2 N (SequenceAverages.N0 D.toSeqDom) → Form0 N (SequenceAverages.N0 D.toSeqDom) →
        Form1 N (SequenceAverages.N0 D.toSeqDom) → Quad (walkSeq D.toSeqDom n mw hmw hC) N := fun A' K' ψ p =>
      ⟨AverageHolo.moveC F₀ (PairConcrete.aC D.toSeqDom • A'), K', ψ, pairRemainder D.toSeqDom Set.univ F₀
        (AverageHolo.moveC F₀ (PairConcrete.aC D.toSeqDom • A')) K' ψ p⟩
    let Z : Form1 N (SequenceAverages.N0 D.toSeqDom) → A.outerI Sb → Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat := fun A' ι =>
      cutAd (D.walkSupport hg (A.outerω Sb ι).X) (1 : Site S.size → G.carrier) (D.pairForm A')
    let U : Form1 N (SequenceAverages.N0 D.toSeqDom) → A.outerI Sb → Config N (SequenceAverages.N0 D.toSeqDom) := fun A' ι =>
      AverageHolo.moveC (D.walkField P hn hg F (A.outerω Sb ι).X) (PairConcrete.aC D.toSeqDom • 𝒜 ι (Z A' ι))
    let Ψ : Form1 N (SequenceAverages.N0 D.toSeqDom) → A.outerI Sb → Quad (walkSeq D.toSeqDom n mw hmw hC) N := fun A' ι =>
      ⟨U A' ι, 0, 0, current (PairConcrete.aC D.toSeqDom) hG (U A' ι)⟩
    let u : Form1 N (SequenceAverages.N0 D.toSeqDom) → A.outerI Sb → Site (SequenceAverages.N0 D.toSeqDom) → GLN := fun A' ι x =>
      (D.cStepTransport n hn (AverageHolo.moveC (F.cast S.size_eq_nn).toConfig (Z A' ι)) (x.cast D.size_eq_N0.symm))⁻¹ * w ι (Z A' ι) x
    ∀ {Pr : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] {𝓛 : Set Pr}, IsOpen 𝓛 →
    ∀ {A' : Pr → Form1 N (SequenceAverages.N0 D.toSeqDom)} {K' : Pr → Form2 N (SequenceAverages.N0 D.toSeqDom)} {ψ : Pr → Form0 N (SequenceAverages.N0 D.toSeqDom)}
      {p : Pr → Form1 N (SequenceAverages.N0 D.toSeqDom)} {φ : Pr → SequenceIndex.LBond (walkSeq D.toSeqDom n mw hmw hC) → Mat},
      (∀ l ∈ 𝓛, AnalyticAt ℂ A' l ∧ AnalyticAt ℂ K' l ∧ AnalyticAt ℂ ψ l ∧ AnalyticAt ℂ p l ∧ AnalyticAt ℂ φ l) →
      (∀ l ∈ 𝓛, (∀ μ x, A' l μ x ∈ G.lieC) ∧ (∀ μ ν x, K' l μ ν x ∈ G.lieC) ∧ (∀ x, ψ l x ∈ G.lieC) ∧ ∀ μ x, p l μ x ∈ G.lieC) →
      (∀ l ∈ 𝓛, ∀ ι X, (A.outerω Sb ι).X ⊆ Yc X → ‖Z (A' l) ι‖ < c₂ * ((S.L : ℝ) ^ n)⁻¹ ∧ ‖Z (A' l) ι‖ < c₁ * ((S.L : ℝ) ^ (n + 1))⁻¹) →
    ∀ (Y : Finset A.cubes.Idx) {ε η : ℝ}, 0 ≤ ε → 0 ≤ η → η ≤ 1 → (∀ l ∈ 𝓛, A.AdmOn Y (Φ (A' l) (K' l) (ψ l) (p l))) →
      (∀ l ∈ 𝓛, A.IsUncut Sb Yc Y (Φ (A' l) (K' l) (ψ l) (p l)) (Ψ (A' l)) (u (A' l)) ε η) →
    ∀ l₀ ∈ 𝓛, AnalyticAt ℂ (fun l => A.uncutPot Sb comp Yc Y (Φ (A' l) (K' l) (ψ l) (p l)) (Ψ (A' l)) (u (A' l)) (φ l)) l₀ := by
  have hcx : G.carrier ≤ G.complexified := AverageHolo.carrier_le_complexified G G.isClosed_mats G.isConnected_carrier
  obtain ⟨ct, Kt, hct, -, Ht⟩ := exists_cStepTransport_moved (N := N) hG hcx hr L
  refine ⟨ct, hct, ?_⟩
  intro S hSL hmT e he R _ D P hPr hPt hee n hn rM f mw hmw hC γ CD ΩD _ A Sb b hb κc comp Yc hg F α hα hαc hY c₁ C₂ hc₁ 𝒜 w hAw F₀ Φ Z U Ψ u Pr _ _ 𝓛 h𝓛 A' K' ψ p φ
    han hlie hZb Y ε η hε hη0 hη1 hΦ hU l₀ hl₀
  classical
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  have h3L : 3 ≤ S.L := S.three_le_L
  have hsmul : ∀ {X : Mat}, X ∈ G.lieC → PairConcrete.aC D.toSeqDom • X ∈ G.lieC := fun h => (GaugeGroup.lieCSubmodule hG).smul_mem _ h
  have hzero : (0 : Mat) ∈ G.lieC := (GaugeGroup.lieCSubmodule hG).zero_mem
  have hF₀ : ∀ μ x, F₀ μ x ∈ G.complexified := fun μ x => hcx ((LatticeKappa.isGField_cast _).2 (GField.isGField_toConfig F) μ x)
  -- the forms of the walks
  have hZl : ∀ l ∈ 𝓛, ∀ ι ρ z, Z (A' l) ι ρ z ∈ G.lieC := fun l hl ι => cutAd_mem_lieC hG _ _ fun μ z => hsmul ((hlie l hl).1 μ _)
  have hZa : ∀ l ∈ 𝓛, ∀ ι, AnalyticAt ℂ (fun l => Z (A' l) ι) l := fun l hl ι => by
    have h1 : AnalyticAt ℂ (fun l => D.pairForm (A' l)) l := analyticAt_pi_iff.2 fun μ => analyticAt_pi_iff.2 fun z =>
      (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (han l hl).1 μ) ((z.cast S.size_eq_nn.symm).cast D.size_eq_N0)).const_smul (c := PairConcrete.aC D.toSeqDom)
    exact (cutAd_analyticAt (D.walkSupport hg (A.outerω Sb ι).X) (1 : Site S.size → G.carrier) _).comp_of_eq h1 rfl
  -- the configuration of the pair
  have hVa : ∀ l ∈ 𝓛, ∀ μ x, AnalyticAt ℂ (fun l => ((AverageHolo.moveC F₀ (PairConcrete.aC D.toSeqDom • A' l) μ x : GLN) : Mat)) l := fun l hl μ x =>
    (RelativeAverage.moveC_analyticAt F₀ _ μ x).comp_of_eq ((han l hl).1.const_smul (c := PairConcrete.aC D.toSeqDom)) rfl
  have hVm : ∀ l ∈ 𝓛, ∀ μ x, AverageHolo.moveC F₀ (PairConcrete.aC D.toSeqDom • A' l) μ x ∈ G.complexified := fun l hl =>
    RetainedSmallField.moveC_mem_complexified hcx F₀ ((LatticeKappa.isGField_cast _).2 (GField.isGField_toConfig F)) _ fun μ x => hsmul ((hlie l hl).1 μ x)
  have hK2 : ∀ l ∈ 𝓛, ∀ μ ν x, AnalyticAt ℂ (fun l => K' l μ ν x) l := fun l hl μ ν x =>
    analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (han l hl).2.1 μ) ν) x
  have hψ0 : ∀ l ∈ 𝓛, ∀ x, AnalyticAt ℂ (fun l => ψ l x) l := fun l hl x => analyticAt_pi_iff.1 (han l hl).2.2.1 x
  -- the third entry of the pair
  let q : Pr → Form1 N (SequenceAverages.N0 D.toSeqDom) := fun l =>
    pairRemainder D.toSeqDom Set.univ F₀ (AverageHolo.moveC F₀ (PairConcrete.aC D.toSeqDom • A' l)) (K' l) (ψ l) (p l)
  have hqa : ∀ l ∈ 𝓛, AnalyticAt ℂ q l := fun l hl => analyticAt_pi_iff.2 fun μ => analyticAt_pi_iff.2 fun x => by
    change AnalyticAt ℂ (fun l => if IsInteriorBond D.toSeqDom Set.univ μ x then _ else _) l
    split_ifs
    · refine ((analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (han l hl).2.2.2.1 μ) x).fun_add ((Ds2_family_analyticAt _ (fun _ => F₀) (fun _ _ => analyticAt_const)
        (fun _ _ => analyticAt_const) K' (hK2 l hl) μ x).fun_sub (Ds2_family_analyticAt _ _ (hVa l hl) (fun ν y => RelativeAverage.inv_analyticAt (hVa l hl ν y)) K'
          (hK2 l hl) μ x))).fun_add ((D0_family_analyticAt _ (fun _ => F₀) (fun _ _ => analyticAt_const) (fun _ _ => analyticAt_const) ψ (hψ0 l hl) μ x).fun_sub
            (D0_family_analyticAt _ _ (hVa l hl) (fun ν y => RelativeAverage.inv_analyticAt (hVa l hl ν y)) ψ (hψ0 l hl) μ x))
    · exact analyticAt_const
  have hql : ∀ l ∈ 𝓛, ∀ μ x, q l μ x ∈ G.lieC := fun l hl μ x => by
    change (if IsInteriorBond D.toSeqDom Set.univ μ x then _ else _) ∈ G.lieC
    split_ifs
    · obtain ⟨-, h2, h3, h4⟩ := hlie l hl
      exact (GaugeGroup.lieCSubmodule hG).add_mem ((GaugeGroup.lieCSubmodule hG).add_mem (h4 μ x) ((GaugeGroup.lieCSubmodule hG).sub_mem (Ds2_mem _ hG hF₀ h2 μ x)
        (Ds2_mem _ hG (hVm l hl) h2 μ x))) ((GaugeGroup.lieCSubmodule hG).sub_mem (D0_mem_lieC hG _ hF₀ h3 μ x) (D0_mem_lieC hG _ (hVm l hl) h3 μ x))
    · exact hzero
  let W : Pr → QuadCoord hG (S := walkSeq D.toSeqDom n mw hmw hC) := fun l => projQC hG (S := walkSeq D.toSeqDom n mw hmw hC) (A' l, K' l, ψ l, q l)
  have hWa : ∀ l ∈ 𝓛, AnalyticAt ℂ W l := fun l hl =>
    ((projQC hG (S := walkSeq D.toSeqDom n mw hmw hC)).analyticAt _).comp_of_eq
      ((han l hl).1.prod ((han l hl).2.1.prod ((han l hl).2.2.1.prod (hqa l hl)))) rfl
  have hWΦ : ∀ l ∈ 𝓛, WalkFamilies.pt hG (T := walkSeq D.toSeqDom n mw hmw hC) F₀ (W l) = Φ (A' l) (K' l) (ψ l) (p l) := fun l hl => by
    unfold WalkFamilies.pt
    rw [show liftQ hG (W l) = (A' l, K' l, ψ l, q l) from liftQ_projQ hG ⟨(hlie l hl).1, (hlie l hl).2.1, (hlie l hl).2.2.1, hql l hl⟩]
    rfl
  -- the data of the walks which stay
  have hmv := fun ι X (hX : (A.outerω Sb ι).X ⊆ Yc X) l (hl : l ∈ 𝓛) => (hAw ι X hX).moved _ (hZl l hl ι) c₁ hc₁ le_rfl (hZb l hl ι X hX).2
  have hWf : ∀ ι, LatticeKappa.IsGField G (D.walkField P hn hg F (A.outerω Sb ι).X) := fun ι =>
    (LatticeKappa.isGField_cast _).2 (GField.isGField_toConfig _)
  let W' : A.outerI Sb → Pr → QuadCoord hG (S := walkSeq D.toSeqDom n mw hmw hC) := fun ι l =>
    if ∃ X, (A.outerω Sb ι).X ⊆ Yc X then
      projQC hG (S := walkSeq D.toSeqDom n mw hmw hC) (𝒜 ι (Z (A' l) ι), 0, 0, current (PairConcrete.aC D.toSeqDom) hG (U (A' l) ι)) else 0
  have hAa : ∀ ι X, (A.outerω Sb ι).X ⊆ Yc X → ∀ l ∈ 𝓛, AnalyticAt ℂ (fun l => 𝒜 ι (Z (A' l) ι)) l := fun ι X hX l hl =>
    (hmv ι X hX l hl).1.comp_of_eq (hZa l hl ι) rfl
  have hUa : ∀ ι X, (A.outerω Sb ι).X ⊆ Yc X → ∀ l ∈ 𝓛, ∀ μ x, AnalyticAt ℂ (fun l => ((U (A' l) ι μ x : GLN) : Mat)) l := fun ι X hX l hl μ x =>
    (RelativeAverage.moveC_analyticAt _ _ μ x).comp_of_eq ((hAa ι X hX l hl).const_smul (c := PairConcrete.aC D.toSeqDom)) rfl
  have hUm : ∀ ι X, (A.outerω Sb ι).X ⊆ Yc X → ∀ l ∈ 𝓛, ∀ μ x, U (A' l) ι μ x ∈ G.complexified := fun ι X hX l hl =>
    RetainedSmallField.moveC_mem_complexified hcx _ (hWf ι) _ fun μ x => hsmul ((hmv ι X hX l hl).2.2.1 μ x)
  have hW'a : ∀ ι, ∀ l ∈ 𝓛, AnalyticAt ℂ (W' ι) l := fun ι l hl => by
    by_cases h : ∃ X, (A.outerω Sb ι).X ⊆ Yc X
    · obtain ⟨X, hX⟩ := h
      rw [show W' ι = _ from funext fun l => ite_eq_left ⟨X, hX⟩]
      exact ((projQC hG (S := walkSeq D.toSeqDom n mw hmw hC)).analyticAt _).comp_of_eq ((hAa ι X hX l hl).prod (analyticAt_const.prod (analyticAt_const.prod
        (analyticAt_pi_iff.2 fun μ => analyticAt_pi_iff.2 fun x => RetainedSmallField.current_family_analyticAt _ hG _ (hUa ι X hX l hl) μ x)))) rfl
    · rw [show W' ι = _ from funext fun l => ite_eq_right h]
      exact analyticAt_const
  have hW'Ψ : ∀ ι X, (A.outerω Sb ι).X ⊆ Yc X → ∀ l ∈ 𝓛,
      WalkFamilies.pt hG (T := walkSeq D.toSeqDom n mw hmw hC) (D.walkField P hn hg F (A.outerω Sb ι).X) (W' ι l) = Ψ (A' l) ι := fun ι X hX l hl => by
    unfold WalkFamilies.pt
    rw [show liftQ hG (W' ι l) = (𝒜 ι (Z (A' l) ι), 0, 0, current (PairConcrete.aC D.toSeqDom) hG (U (A' l) ι)) from
      (congrArg _ (ite_eq_left ⟨X, hX⟩)).trans (liftQ_projQ hG ⟨(hmv ι X hX l hl).2.2.1, fun _ _ _ => hzero, fun _ => hzero, fun μ x => current_mem _ hG (hUm ι X hX l hl) μ x⟩)]
    rfl
  -- the matrices of the walks on the sets of the walks
  let u' : Pr → A.outerI Sb → Site (SequenceAverages.N0 D.toSeqDom) → GLN := fun l ι x =>
    if (∃ X, (A.outerω Sb ι).X ⊆ Yc X) ∧ x ∈ (A.outerω Sb ι).X then u (A' l) ι x else 1
  have hu'u : ∀ ι X, (A.outerω Sb ι).X ⊆ Yc X → ∀ l, ∀ x ∈ (A.outerω Sb ι).X, u' l ι x = u (A' l) ι x := fun ι X hX l x hx => ite_eq_left ⟨⟨X, hX⟩, hx⟩
  have hXY : ∀ X₀ : Set (Site (SequenceAverages.N0 D.toSeqDom)), X₀ ⊆ Site.cast D.size_eq_N0 '' ((S.grid (e + n) hg).unionSites (D.meetingCubes hg X₀) : Set (Site S.size)) :=
    fun X₀ x' hx' => by
    obtain ⟨x, rfl⟩ := Site.cast_surjective D.size_eq_N0 x'
    exact ⟨x, mem_unionSites.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, x, hx', rfl⟩), rfl⟩
  have hfar : ∀ X₀ : Set (Site (SequenceAverages.N0 D.toSeqDom)), ∀ x ∈ (S.grid (e + n) hg).unionSites (D.meetingCubes hg X₀), ∀ y,
      dinf x y ≤ 2 * S.L ^ (n + 1) → y ∈ D.walkSupport hg X₀ := fun X₀ x hx y hy => by
    by_contra h
    have h4 := (S.grid (e + n) hg).distGE_unionSites (r := 1) (X := D.meetingCubes hg X₀) (Y := (Cubes.enlarge (D.meetingCubes hg X₀))ᶜ)
      (fun c hc c' hc' h7 => (Finset.mem_compl.1 hc') (Cubes.mem_enlarge.2 ⟨c, hc, h7⟩)) x hx y
      (mem_unionSites.2 (Finset.mem_compl.2 fun h7 => h (mem_unionSites.2 h7)))
    rw [one_mul] at h4
    replace h4 : S.L ^ (e + n) ≤ dinf x y := h4.trans (Nat.sub_le _ _)
    have h5 : 3 * S.L ^ (n + 1) ≤ S.L ^ (n + 2) := by rw [pow_succ S.L (n + 1), mul_comm]; exact Nat.mul_le_mul_left _ h3L
    have h6 : S.L ^ (n + 2) ≤ S.L ^ (e + n) := Nat.pow_le_pow_right S.L_pos (by omega)
    have h7 : 1 ≤ S.L ^ (n + 1) := pow_pos S.L_pos _
    omega
  have hu1 : ∀ ι x, ∀ l ∈ 𝓛, AnalyticAt ℂ (fun l => ((u' l ι x : GLN) : Mat)) l := fun ι x l hl => by
    by_cases h : (∃ X, (A.outerω Sb ι).X ⊆ Yc X) ∧ x ∈ (A.outerω Sb ι).X
    · rw [show (fun l => ((u' l ι x : GLN) : Mat)) = fun l => ((u (A' l) ι x : GLN) : Mat) from funext fun l => congrArg _ (ite_eq_left h)]
      obtain ⟨⟨X, hX⟩, hx⟩ := h
      obtain ⟨x, hxY, rfl⟩ := hXY _ hx
      obtain ⟨hWΩ, r1, r2⟩ := hY ι X hX
      have hxW : x ∈ D.walkSupport hg (A.outerω Sb ι).X := hfar _ x hxY x (by rw [dinf_self]; exact Nat.zero_le _)
      have hP : ∀ y ν σ, plaqCorners y ν σ ⊆ D.walkSupport hg (A.outerω Sb ι).X → (plaqDev F (y, ν, σ) : ℝ) ≤ α * (S.spacing 0 / S.spacing n) ^ 2 := fun y ν σ h => by
        have h4 := plaqDev_extend_le_of_mem_regularFields D P.hG hα.le r1 F hnk (Finset.subset_inter h (h.trans hWΩ))
        rwa [SupportField.extend_restrict] at h4
      have h1 := (Ht hSL hmT D P hPr hPt hn hα.le hαc hP x (hfar _ x hxY) (fun h => r2 x hxW n ((D.toDomSeq.mem_iff x (n + 1)).1 h)) _ (hZl l hl ι) ct hct le_rfl
        (hZb l hl ι X hX).1).2.2
      have h2 : AnalyticAt ℂ (fun l => ((D.cStepTransport n hn (AverageHolo.moveC (F.cast S.size_eq_nn).toConfig (Z (A' l) ι)) x : GLN) : Mat)) l := h1.comp_of_eq (hZa l hl ι) rfl
      have h3 : AnalyticAt ℂ (fun l => ((w ι (Z (A' l) ι) (x.cast D.size_eq_N0) : GLN) : Mat)) l := ((hmv ι X hX l hl).2.1 _).comp_of_eq (hZa l hl ι) rfl
      have h4 := (RelativeAverage.inv_analyticAt h2).fun_mul h3
      change AnalyticAt ℂ (fun l => (((D.cStepTransport n hn (AverageHolo.moveC (F.cast S.size_eq_nn).toConfig (Z (A' l) ι)) ((x.cast D.size_eq_N0).cast D.size_eq_N0.symm))⁻¹ : GLN) : Mat) *
        ((w ι (Z (A' l) ι) (x.cast D.size_eq_N0) : GLN) : Mat)) l
      rwa [Site.cast_symm_cast]
    · rw [show (fun l => ((u' l ι x : GLN) : Mat)) = fun _ => ((1 : GLN) : Mat) from funext fun l => congrArg _ (ite_eq_right h)]
      exact analyticAt_const
  -- the potential for the replaced data
  have hW'Ψf : ∀ l ∈ 𝓛, ∀ ι X, (A.outerω Sb ι).X ⊆ Yc X →
      (fun ι => WalkFamilies.pt hG (T := walkSeq D.toSeqDom n mw hmw hC) (D.walkField P hn hg F (A.outerω Sb ι).X) (W' ι l)) ι = Ψ (A' l) ι := fun l hl ι X hX => hW'Ψ ι X hX l hl
  have hrefl : ∀ (Θ : Quad (walkSeq D.toSeqDom n mw hmw hC) N) X₀, Θ.EqOn Θ X₀ := fun Θ X₀ => ⟨fun _ _ => rfl, fun _ _ _ _ => ⟨rfl, rfl⟩, fun _ _ _ _ _ _ _ => rfl⟩
  have heq : ∀ (Θ Θ' : Quad (walkSeq D.toSeqDom n mw hmw hC) N) X₀, Θ = Θ' → Θ.EqOn Θ' X₀ := by rintro Θ _ X₀ rfl; exact hrefl Θ X₀
  have key := A.uncutPot_analytic (comp := comp) hb hcx hε hη0 hη1 h𝓛 (U := F₀) (w := W) (V := fun ι => D.walkField P hn hg F (A.outerω Sb ι).X) (w' := W') (u := u') (f := φ)
    hWa hW'a (fun l hl => (han l hl).2.2.2.2) (fun ι x l hl => ⟨hu1 ι x l hl, RelativeAverage.inv_analyticAt (hu1 ι x l hl)⟩)
    (fun l hl => by rw [hWΦ l hl]; exact hΦ l hl)
    (fun l hl ι X h1 hX => by
      rw [hWΦ l hl, hW'Ψf l hl ι X hX]
      obtain ⟨h2, h3, h4⟩ := hU l hl ι X h1 hX
      exact ⟨h2, h3, fun x hx Z₀ => by rw [hu'u ι X hX l x hx]; exact h4 x hx Z₀⟩) hl₀
  refine key.congr ((h𝓛.mem_nhds hl₀) |> Filter.mem_of_superset <| fun l hl => ?_)
  change A.uncutPot Sb comp Yc Y _ _ _ _ = A.uncutPot Sb comp Yc Y _ _ _ _
  rw [hWΦ l hl]
  exact (A.uncutPot_congr hb ((hΦ l hl).mono A.uncutSet_subset) (fun ι X h1 hX => (hU l hl ι X h1 hX).1) (hrefl _ _) (fun ι X _ hX => heq _ _ _ (hW'Ψ ι X hX l hl).symm)
    (fun ι X _ hX x hx => (hu'u ι X hX l x hx).symm) (fun _ _ => rfl)).symm

end WilsonLoop

end CoreLean

end
