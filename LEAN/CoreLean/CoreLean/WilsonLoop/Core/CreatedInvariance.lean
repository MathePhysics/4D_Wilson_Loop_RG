module

public import CoreLean.StepActPairCongr
public import CoreLean.StepActGauge
public import CoreLean.StepRate
public import CoreLean.LARowsGaugeC
public import CoreLean.LAJLocal
public import CoreLean.WilsonLoop.Core.CreatedTerms

@[expose] public section

/-!
# The invariance and the locality of the created terms

`cor:step-r-invariance`(i) (Core, `BALABAN_CORE.tex`), with the locality in `prop:step-r-family`: the function `𝖤(X')` of a system of data
at a quadruple which represents on `X'` the same pair as the transform `q^u` of `q` is the function at `q`, when the potentials satisfy
`𝐕(Y; q', Ad_uA) = 𝐕(Y; q, A)`. For `u = 1` this is the locality.

* `actTerm_gauge_data`: the integrands of the activities.
* `ActStep.SamePair.mono`: the restriction to a smaller set.
* `Em_zero_gauge`: the functions `𝖤(X')`.
* `exists_rows_transform`: the rows at a quadruple which agrees with `q^u` on a set.
* `CreatedSetting.createdPot_gauge`: the potentials `𝐕_𝐑`; `createdTerm_gauge`: the new terms.
-/

open scoped Classical Matrix.Norms.L2Operator
open Finset

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge RetainedSmallField SequenceOperators

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-! ### The sets of a term -/

/-- The cubes of the coarser grid which contain a cube of `X^{∼k}` lie in the `k`-fold enlargement of those which contain a cube of
`X`. -/
theorem cover_enlargeIter_subset {n : ℕ} [NeZero n] {g G : CubeGrid n} (h : g.side ∣ G.side) (k : ℕ) (X : Finset g.Idx) :
    CubeGrid.cover g G (Cubes.enlargeIter k X) ⊆ Cubes.enlargeIter k (CubeGrid.cover g G X) := by
  induction k with
  | zero => exact Finset.Subset.refl _
  | succ k ih =>
    intro Q hQ
    obtain ⟨c, hc, rfl⟩ := CubeGrid.mem_cover.1 hQ
    rw [Cubes.enlargeIter_succ] at hc ⊢
    obtain ⟨c₀, hc₀, ht⟩ := Cubes.mem_enlarge.1 hc
    exact Cubes.mem_enlarge.2 ⟨_, ih (CubeGrid.mem_cover.2 ⟨c₀, hc₀, rfl⟩), CubeGrid.Touch.parent h ht⟩

/-- The enlargement of the cubes of `π_n`. -/
theorem enlarge_scaleGrid (Z : Finset (scaleGrid S n).Idx) : Cubes.enlarge Z = Contracted.Grid.tilde (g := scaleGrid S n) Z := by
  ext c'
  rw [Cubes.mem_enlarge]
  constructor
  · rintro ⟨c, hc, ht⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, c, hc, Cubes.touch_iff_grid_touch.1 ht⟩
  · intro h
    obtain ⟨-, c, hc, ht⟩ := Finset.mem_filter.1 h
    exact ⟨c, hc, Cubes.touch_iff_grid_touch.2 ht⟩

/-- A cube of `X^∼` lies in the union of the coarser cubes which contain a cube of `X^∼`, on a torus with any description of its period. -/
theorem cell_subset_prime (g : Contracted.Grid) {h n' : ℕ} (hn : g.n = (2 * h + 1) * n') {p : ℝ} (hp : g.s * g.N = p)
    {X : Finset g.Idx} {c : g.Idx} (hc : c ∈ Contracted.Grid.tilde X) :
    cell g.a (fun ν => ((g.a * ((c ν).val : ℝ) : ℝ) : AddCircle p)) ⊆
      ⋃ C ∈ Contracted.Grid.prime hn X, cell (((2 * h + 1 : ℕ) : ℝ) * g.a)
        (fun ν => ((((2 * h + 1 : ℕ) : ℝ) * g.a * ((C ν).val : ℝ) : ℝ) : AddCircle p)) := by
  subst hp
  exact (Contracted.Grid.cube_subset_coarse (hn := hn) c).trans
    (Set.subset_biUnion_of_mem (u := fun C => (Contracted.Grid.coarse g h n' hn).cube C) (Finset.mem_image_of_mem _ hc))

/-- The cubes of `Y^{∼3}` lie in the smallest union of cubes of `π_{n+1}` which contains them. -/
theorem gset_tilde_subset (hj : n + 1 ≤ S.k) (Y : Finset (scaleGrid S n).Idx) :
    gset S n (Contracted.Grid.tilde (Contracted.Grid.tilde (Contracted.Grid.tilde Y))) ⊆ gset S (n + 1) (coarseSet S hj Y) := by
  refine Set.iUnion₂_subset fun c hc => ?_
  have h1 := cell_subset_prime (scaleGrid S n) (scaleCells_succ S hj) (scaleGrid_period S (by omega)) hc
  refine h1.trans (le_of_eq ?_)
  unfold gset gctr
  rw [gridSide_succ]
  rfl

/-- `Y^{∼3}` lies in the smallest union of cubes of `π_{n+1}` which contains it. -/
theorem gset_enlarge_subset (hj : n + 1 ≤ S.k) (Y : Finset (scaleGrid S n).Idx) :
    gset S n (Cubes.enlargeIter 3 Y) ⊆ gset S (n + 1) (coarseSet S hj Y) := by
  have e3 : Cubes.enlargeIter 3 Y = Contracted.Grid.tilde (g := scaleGrid S n) (Contracted.Grid.tilde (Contracted.Grid.tilde Y)) := by
    rw [← enlarge_scaleGrid, ← enlarge_scaleGrid, ← enlarge_scaleGrid]
    rw [Cubes.enlargeIter_succ, Cubes.enlargeIter_succ, Cubes.enlargeIter_succ]
    rfl
  rw [e3]
  exact gset_tilde_subset hj Y

/-- The sites of `X^{∼3}` lie in `X'` if `X̂^{∼3} ⊂ X'`. -/
theorem FinerIdx.dom_subset_coarse {hj : n + 1 ≤ S.k} (i : FinerIdx (Nat.le_of_succ_le hj)) {X' : Finset (scaleGrid S (n + 1)).Idx}
    (hX : coarseSet S hj i.hat ⊆ X') {x : Site (SequenceAverages.N0 S)} (hx : x ∈ RetainedSmallField.fineSet S i.dom) :
    S.ef x ∈ gset S (n + 1) X' :=
  (gset_subset_iff hj).2 hX (gset_enlarge_subset hj _ ((gset_subset_iff (Nat.le_of_succ_le hj)).2
    (cover_enlargeIter_subset (side_dvd i.1) 3 i.2) (i.dom_subset hx)))

section Terms

variable {Pr Pr' : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] [NormedAddCommGroup Pr'] [NormedSpace ℂ Pr'] {𝓛 : Set Pr}
  {𝓛' : Set Pr'} {Gm Gm' : Type*} {κ E₀ ε t : ℝ} {Λ : Finset (scaleGrid S (n + 1)).Idx} {Sb : Set (Bd S n)}

omit [NeZero N] in
/-- **The integrands of two data without marked factors agree** at `Ad_uB` and `B`, if the cut-offs do and if the potentials of the
domains `Y` with `Y^{∼3} ⊂ Z` do at the small real fields. -/
theorem actTerm_gauge_data (hj : n + 1 ≤ S.k) (d₁ : FluctData G S n Λ Sb 𝓛 ℂ Gm κ E₀ ε t) (d₂ : FluctData G S n Λ Sb 𝓛' ℂ Gm' κ E₀ ε t)
    (ht : 0 < t) {u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hu : ∀ x, u x ∈ G.carrier)
    (hχ : ∀ b, ∀ X ∈ G.lie, ∀ v ∈ G.carrier, d₁.χ b (Ad v X) = d₂.χ b X) {l₁ : Pr} {l₂ : Pr'} {Z : Finset (scaleGrid S (n + 1)).Idx}
    (hV : ∀ Y, (scaleGrid S n).Conn Y → coarseSet S hj Y ⊆ Z → ∀ B ∈ SmallFd G (S₀ S n Sb Y) t,
      d₁.V Y l₁ (AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) B) = d₂.V Y l₂ B)
    {p : Finset (Finset (scaleGrid S n).Idx) × Finset (Bd S n)} (hp : p ∈ d₁.pairs hj ∅ Z) (B : Fd N S n)
    (hB : ∀ μ y, B μ y ∈ G.lie) :
    d₁.actTerm ∅ l₁ p.1 (d₁.cutF ∅ p.1 p.2) (AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) B) = d₂.actTerm ∅ l₂ p.1 (d₂.cutF ∅ p.1 p.2) B := by
  obtain ⟨hD, -, -, hcov⟩ := (Finset.mem_filter.1 hp).2
  have hY0 : ∀ D, d₁.Y0 ∅ D = d₂.Y0 ∅ D := fun D => rfl
  have hc : d₁.cutF ∅ p.1 p.2 (AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) B) = d₂.cutF ∅ p.1 p.2 B := by
    have h1 : ∀ b : Bd S n, d₁.χ b (AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) B b.1 b.2) = d₂.χ b (B b.1 b.2) := fun b =>
      hχ b _ (hB _ _) _ (hu _)
    unfold FluctData.cutF
    rw [hY0]
    simp only [h1]
  unfold FluctData.actTerm
  rw [hc]
  by_cases h0 : d₂.cutF ∅ p.1 p.2 B = 0
  · rw [h0, zero_smul, zero_smul]
  refine congrArg (d₂.cutF ∅ p.1 p.2 B • ·) (congrArg₂ (· • ·) (Finset.prod_congr rfl fun Y hY => ?_) rfl)
  have hsm : ∀ b ∈ S₀ S n Sb (d₂.Y0 ∅ p.1), ‖B b.1 b.2‖ < t := fun b hb => by
    by_contra hlt
    refine h0 ?_
    unfold FluctData.cutF
    rw [Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ b, hb⟩) (d₂.χ_zero b _ (hB _ _) (not_lt.1 hlt)), zero_mul,
      Complex.ofReal_zero]
  have hYs : Y ⊆ d₂.Y0 ∅ p.1 := fun c hc => Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨Y, hY, hc⟩)
  have hSY : S₀ S n Sb Y ⊆ S₀ S n Sb (d₂.Y0 ∅ p.1) := fun b hb =>
    ⟨hb.1, (gset_subset_iff (Nat.le_of_succ_le hj)).2 hYs hb.2.1, (gset_subset_iff (Nat.le_of_succ_le hj)).2 hYs hb.2.2⟩
  have hcut : WalkFamilies.cut (S₀ S n Sb Y) B ∈ SmallFd G (S₀ S n Sb Y) t := by
    refine ⟨fun μ y => ?_, fun μ y h => ite_eq_right h, fun μ y => ?_⟩
    · unfold WalkFamilies.cut; split_ifs
      · exact hB μ y
      · exact GaugeGroup.zero_mem_lie G
    · unfold WalkFamilies.cut; split_ifs with h
      · exact hsm (μ, y) (hSY h)
      · rw [norm_zero]; exact ht
  have hcomm : WalkFamilies.cut (S₀ S n Sb Y) (AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) B) =
      AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) (WalkFamilies.cut (S₀ S n Sb Y) B) := by
    funext μ y
    unfold WalkFamilies.cut
    show (if _ then Ad _ (B μ y) else 0) = Ad _ (if _ then B μ y else 0)
    split_ifs
    · rfl
    · exact (map_zero (RelativeAverage.AdL _)).symm
  have hYZ : coarseSet S hj Y ⊆ Z := (coarseSet_mono (hYs.trans Finset.subset_union_left)).trans hcov.1
  rw [hcomm, hV Y (hD Y hY).1 hYZ _ hcut]

end Terms

section Functions

variable {rM : ℝ} {Fa : ActNums} {hj : n + 1 ≤ S.k} {mw : ℕ} {hmw : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw}
  {γa CD : ℝ} (𝒮 : ActStep hG rM Fa hj hmw hC γa CD)

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw hC

/-- The quadruples represent the same pair on the smaller sets. -/
theorem SamePair_mono {Z Z' : Finset (scaleGrid S (n + 1)).Idx} (hZ : Z ⊆ Z') {q q' : Quad (TT) N} (h : 𝒮.SamePair Z' q q') :
    𝒮.SamePair Z q q' where
  ok := h.ok
  ok' := h.ok'
  adm := h.adm.mono (ActStep.Zm_mono 𝒮 hZ)
  adm' := h.adm'.mono (ActStep.Zm_mono 𝒮 hZ)
  U_eq μ x h1 h2 := h.U_eq μ x (ActStep.Zm_mono 𝒮 hZ h1) (ActStep.Zm_mono 𝒮 hZ h2)
  J_eq := h.J_eq.mono (ActStep.Zm_mono 𝒮 hZ)

variable {Pr Pr' : Type*} [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] [NormedAddCommGroup Pr'] [NormedSpace ℂ Pr']
  [FiniteDimensional ℂ Pr] [FiniteDimensional ℂ Pr'] {𝓛 : Set Pr} {𝓛' : Set Pr'} {Gm Gm' : Type*} {κ E₀ ε t : ℝ}
  {Λ : Finset (scaleGrid S (n + 1)).Idx} {Sb : Set (Bd S n)}

/-- **The function `𝖤(X')` at `q'` and at `q`**: `q'` represents on `X'` the same pair as `q^u`, and the potentials of the domains `Y` with
`Y^{∼3} ⊂ X'` are equal at `Ad_uB` and `B`. -/
theorem Em_zero_gauge (hRX : 32 * S.L ≤ Fa.RX + 9) (hle : G.carrier ≤ G.complexified) (hSb : Sb ⊆ bStarO S n) (ht : 0 < t)
    (d₁ : FluctData G S n Λ Sb 𝓛 ℂ Gm κ E₀ ε t) (d₂ : FluctData G S n Λ Sb 𝓛' ℂ Gm' κ E₀ ε t)
    {u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hu : ∀ x, u x ∈ G.carrier)
    (hχ : ∀ b, ∀ X ∈ G.lie, ∀ v ∈ G.carrier, d₁.χ b (Ad v X) = d₂.χ b X) {l₁ : Pr} {l₂ : Pr'}
    {X' : Finset (scaleGrid S (n + 1)).Idx} (hV : ∀ Y, (scaleGrid S n).Conn Y → coarseSet S hj Y ⊆ X' → ∀ B ∈ SmallFd G (S₀ S n Sb Y) t,
      d₁.V Y l₁ (AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) B) = d₂.V Y l₂ B) {q q' : Quad (TT) N}
    (hq : WalkFamilies.Admissible 𝒮.hD Fa.RW (Fa.dom G γa (T := TT) n (hM := 𝒮.hM) (hR := 𝒮.hR)) (𝒮.Zm X') q)
    (hs : 𝒮.SamePair X' (q.gauge u) q') :
    𝒮.Em d₁ (fun _ => 0) q' l₁ X' = 𝒮.Em d₂ (fun _ => 0) q l₂ X' := by
  unfold ActStep.Em
  refine congrArg (fun H => TreeGraph.EX (PolymerGrid.incP (polyX Λ X')) Subtype.val H X') (funext fun Z => ?_)
  have hZ : Z.1 ⊆ X' := (Finset.mem_filter.1 Z.2).2
  rw [ActStep.actHm_zero, ActStep.actHm_zero, ActStep.actH_pair hRX (SamePair_mono 𝒮 hZ hs) hSb d₁ ∅ l₁]
  exact ActStep.actH_gauge 𝒮 (hq.mono (ActStep.Zm_mono 𝒮 hZ)) hle hu hSb d₁ d₂ rfl fun p hp B hB =>
    actTerm_gauge_data hj d₁ d₂ ht hu hχ (fun Y hY hYZ => hV Y hY (hYZ.trans hZ)) hp B hB

end Functions

/-! ### The second entry and the rows -/

omit [NeZero N] in
/-- **The second entry of a quadruple at an interior bond of a set reads the quadruple on the set.** -/
theorem quadJ_eqOn {S : SeqDom} {Φ Φ' : Quad S N} {W : Set (Site (SequenceAverages.N0 S))} (h : Φ'.EqOn Φ W) {μ : Fin 4}
    {x : Site (SequenceAverages.N0 S)} (hI : IsInteriorBond S W μ x) : Φ'.J μ x = Φ.J μ x := by
  have h1 : Ds2 (PairConcrete.aC S) Φ'.U Φ'.K μ x = Ds2 (PairConcrete.aC S) Φ.U Φ.K μ x := by
    unfold Ds2
    refine Finset.sum_congr rfl fun ν _ => ?_
    split_ifs with hνμ
    · obtain ⟨p1, p2⟩ := hI.2 ν hνμ
      have q2 : x - unit _ ν + unit _ ν ∈ W := p2.2.2.1
      have e : Φ'.U ν (x - unit _ ν) = Φ.U ν (x - unit _ ν) := (h.2.1 ν _ p2.1 q2).1
      have e1 : Φ'.K ν μ x = Φ.K ν μ x := h.2.2 ν μ x p1.1 p1.2.2.1 p1.2.1 (by rw [add_right_comm]; exact p1.2.2.2)
      have e2 : Φ'.K ν μ (x - unit _ ν) = Φ.K ν μ (x - unit _ ν) :=
        h.2.2 ν μ _ p2.1 p2.2.2.1 p2.2.1 (by rw [add_right_comm]; exact p2.2.2.2)
      unfold Dbw
      simp only [Config.val, Bond.pos, Bool.false_eq_true, if_false, e, e1, e2]
    · rfl
  have h2 : D0 (PairConcrete.aC S) Φ'.U Φ'.ψ μ x = D0 (PairConcrete.aC S) Φ.U Φ.ψ μ x := by
    unfold D0 Dfw
    rw [(h.2.1 μ x hI.1.1 hI.1.2).1, h.1 _ hI.1.1, h.1 _ hI.1.2]
  show Ds2 (PairConcrete.aC S) Φ'.U Φ'.K μ x + D0 (PairConcrete.aC S) Φ'.U Φ'.ψ μ x + Φ'.p μ x =
    Ds2 (PairConcrete.aC S) Φ.U Φ.K μ x + D0 (PairConcrete.aC S) Φ.U Φ.ψ μ x + Φ.p μ x
  rw [h1, h2, (h.2.1 μ x hI.1.1 hI.1.2).2]

/-- **The rows at a quadruple which agrees on `X ∪ Z` with the transform `q^u`**, and at the field `Ad_uA`, are the transforms of those at
`q` and `A`. -/
theorem exists_rows_transform (G : GaugeGroup N) (hGc : IsClosed G.mats) (hN : 1 ≤ N) (h : ℕ) (h28 : 28 ≤ 2 * h + 1) (rM : ℝ)
    (hrM : 0 < rM) :
    ∃ c Cb : ℝ, 0 < c ∧ 0 ≤ Cb ∧ ∀ {hG : G.LieInput} {S : SeqDom} {n : ℕ} {F : WalkNums} {hj : n < S.k} {mw : ℕ}
      {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {Q : PairSetting hG S}
      {U : Config N (SequenceAverages.N0 S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}
      (O : StepObjs hG rM F hj hmw' hC Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇), hS S = h →
      (∀ l, 4 * hS S + 4 ≤ nn (hS S) S.mT S.k l) → 2 * S.L ≤ (walkSeq S n mw hmw' hC).R →
      2 * (S.L : ℝ) ≤ (((walkSeq S n mw hmw' hC).R * S.L ^ mw : ℕ) : ℝ) → S.L ^ 3 ≤ S.L ^ mw → 3 * S.L ≤ S.L ^ mw → 8 ≤ S.R →
      (∀ q, QXT (hM := O.hM) (hR := O.hR) (N := N) G F.ccube F.cE F.RX γ F.β q 0 ⊆ QSmall G c 9 q) → G.carrier ≤ G.complexified →
      ∀ {U₁ U' : Config N (SequenceAverages.N0 (walkSeq S n mw hmw' hC))}
        {v₁ v' : Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw' hC)) × Form2 N (SequenceAverages.N0 (walkSeq S n mw hmw' hC)) ×
          Form0 N (SequenceAverages.N0 (walkSeq S n mw hmw' hC)) × Form1 N (SequenceAverages.N0 (walkSeq S n mw hmw' hC))} {g : ℝ}
        {A : Form1 N (nn (hS S) S.mT S.k n)} {X Z : Finset (scaleGrid S n).Idx}
        {u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}, (∀ x, u x ∈ G.carrier) →
        FieldData O U₁ v₁ g A X Z → (∀ ν z, A ν z ∈ G.lieC) →
          (Quad.move U' v').EqOn ((Quad.move U₁ v₁).gauge u) ((walkSeq S n mw hmw' hC).ef ⁻¹' gset S n (X ∪ Z)) →
          (1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖(g : ℂ) • A‖ ≤ a7 (hS S) rM →
          Cul (hS S) rM * ((1 + 2 * Lr (hS S) ^ 3 * Cb) * ‖(g : ℂ) • A‖) ^ 2 ≤ a7 (hS S) rM →
          ∀ b : retainedTripleSetRows (S := walkSeq S n mw hmw' hC)
            (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (wcells S n mw hmw' hC X)) (wcells S n mw hmw' hC Z)),
            rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U' v') (AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) A) b.val =
              Ad (u (BlockFormDirichlet.LayerBump.initialFine (walkSeq S n mw hmw' hC) b.val))
                (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (Quad.move U₁ v₁) A b.val) := by
  obtain ⟨c, Cb, hc, hCb, hR⟩ := rows_quad_gauge_C G hGc hN h h28 rM hrM
  refine ⟨c, Cb, hc, hCb, fun {hG S n F hj mw hmw' hC Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇} O hSh hlev hR2 hRM hML h3L hR8 h𝔔 hle
    {U₁ U' v₁ v' g A X Z u} hu hd hA hEq hA1 hA2 b => ?_⟩
  have hadm := hd.adm
  have hadmu := admissible_QXT_gauge (S := walkSeq S n mw hmw' hC) (hD := O.hD) (RW' := F.RW) (ccube := F.ccube) (cE := F.cE)
    (RX := F.RX) (γ := γ) (β := F.β) (Φ := Quad.move U₁ v₁) (k := u) hG hle hu hadm
  rw [← YSigma_gcells X Z] at hadm hadmu hEq
  have h1 := hR S hSh hj mw hmw' hC O.hD hlev hR2 hRM hML hR8 _ h𝔔 hG U₁ v₁ u (fun x => hle (hu x)) le_rfl (fun z Y => by
    rw [SmallPlaquettes.norm_Ad_unitary G (hu z), one_mul]) hadm hadmu O.σ.cset O.σ.bset (fun c hc => (O.σ_c c).1 hc) g A hA
      (by rw [one_mul]; exact hA1) (by rw [one_mul]; exact hA2)
  have h2 := rowsQ_local S n mw hmw' hC hj hlev O.hD h3L hR8 hG O.σ.cset O.σ.bset (fun c hc => (O.σ_c c).1 hc) rM g _ _
    (fun κ x hx hx' => (hEq.2.1 κ x hx hx').1) (AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) A) (AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) A)
      (fun _ _ _ _ => rfl) (Quad.move U' v') ((Quad.move U₁ v₁).gauge u) rfl rfl
  exact congrFun (h2.trans h1) b

/-! ### The potentials and the new terms -/

omit [NeZero N] in
/-- The transforms of the small fields are small. -/
theorem smallFd_adF {R : Set (Bd S n)} {t : ℝ} {u : Site (nn (hS S) S.mT S.k n) → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hu : ∀ x, u x ∈ G.carrier)
    {B : Fd N S n} (hB : B ∈ SmallFd G R t) : AdF u B ∈ SmallFd G R t := by
  refine ⟨fun μ y => G.Ad_mem_lie (hu y) (hB.1 μ y), fun μ y h => ?_, fun μ y => ?_⟩
  · show Ad (u y) (B μ y) = 0
    rw [hB.2.1 μ y h]; exact map_zero (RelativeAverage.AdL _)
  · show ‖Ad (u y) (B μ y)‖ < t
    rw [SmallPlaquettes.norm_Ad_unitary G (hu y)]; exact hB.2.2 μ y

section Created

variable {rM : ℝ} {F : WalkNums} {hj : n < S.k} {mw : ℕ}
  {hmw' : mw ≤ (oldSeq S n).mM} {hC : RetainedBaseCells (oldSeq S n) mw} {Q : PairSetting hG S}
  {U : Config N (SequenceAverages.N0 S)} {γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇ : ℝ}

set_option hygiene false in
local notation "TT" => WalkFamilies.walkSeq S n mw hmw' hC
set_option hygiene false in
local notation "gT" => wcells S n mw hmw' hC

variable {Pr Pr' : Type*} {𝓛 : Set Pr} {𝓛' : Set Pr'} {w : Pr → QuadCoord hG (S := WalkFamilies.walkSeq S n mw hmw' hC)}
  {w' : Pr' → QuadCoord hG (S := WalkFamilies.walkSeq S n mw hmw' hC)}
  {U₁ U' : Config N (SequenceAverages.N0 (WalkFamilies.walkSeq S n mw hmw' hC))} {g : ℝ} {T : Finset (FinerIdx hj.le)}
  {f : FinerIdx hj.le → Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ}
  {O : StepObjs hG rM F hj hmw' hC Q U γ B κp c₁₂ C₁₉ a₃ a₅ αb C₁₇}
  {𝔇 : FinerIdx hj.le → Set (Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))}
  {V : Pr → Config N (SequenceAverages.N0 S)} {V' : Pr' → Config N (SequenceAverages.N0 S)}
  {A' : Pr → Form1 N (SequenceAverages.N0 S)} {A'' : Pr' → Form1 N (SequenceAverages.N0 S)} {α : ℝ}
  {P : Pr → FinerIdx hj.le → BaseForms N S} {P' : Pr' → FinerIdx hj.le → BaseForms N S} {m : MoveNums} {κ Bb η cζ : ℝ}
  {ϱ : Fin (n + 1) → ℝ} {X' : Finset (scaleGrid S (n + 1)).Idx} {Sb : Set (Bd S n)} {t : ℝ}
  {u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}

/-- **The potentials `𝐕_𝐑(Y; q', Ad_uA) = 𝐕_𝐑(Y; q, A)`** (`prop:r-potentials-pairs`(i)) at a quadruple `q'` which agrees on `X'` with
the transform `q^u`, over real pairs; the terms are invariant at real pairs. The hypothesis on the rows is `exists_rows_transform`. -/
theorem CreatedSetting.createdPot_gauge (h : CreatedSetting O U₁ w g T f 𝔇 V A' α P m κ Bb η cζ ϱ X' Sb 𝓛 t)
    (h' : CreatedSetting O U' w' g T f 𝔇 V' A'' α P' m κ Bb η cζ ϱ X' Sb 𝓛' t) (hκ : 0 < κp)
    (hT : ∀ i ∈ T, Cubes.IsConn i.2 ∧ ReadsOn i.dom (f i)) {l : Pr} (hl : l ∈ 𝓛) {l' : Pr'} (hl' : l' ∈ 𝓛')
    (hu : ∀ x, u x ∈ G.carrier) (hle : G.carrier ≤ G.complexified) (hV : V' l' = (V l).gauge u) (hP : ∀ i ∈ T, (P l i).IsReal G)
    (hP' : ∀ i ∈ T, (P' l' i).IsReal G) (hinv : ∀ i ∈ T, RealInvariant G i.dom (𝔇 i) (f i))
    (hEq : (WalkFamilies.pt hG U' (w' l')).EqOn ((WalkFamilies.pt hG U₁ (w l)).gauge u) ((TT).ef ⁻¹' gset S (n + 1) X'))
    (h16 : ∀ Y, Cubes.IsConn Y → coarseSet S hj Y ⊆ X' → ∀ A ∈ SmallFd G (S₀ S n Sb Y) t, ∀ i ∈ T, i.hat ⊆ Y →
      16 * Real.exp (112 * κp) * retainedTripleSetLayerNorm
        (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT i.hat)) (gT (Y \ i.hat))) (fun _ => 1)
          (rowsOf (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT i.hat)) (gT (Y \ i.hat)))
            (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (WalkFamilies.pt hG U₁ (w l)) A)) ≤ c₁₂)
    (hrow : ∀ Y, Cubes.IsConn Y → coarseSet S hj Y ⊆ X' → ∀ A ∈ SmallFd G (S₀ S n Sb Y) t, ∀ i ∈ T, i.hat ⊆ Y →
      ∀ b : retainedTripleSetRows (S := TT) (ZSigma O.hD S.mM n (centreYc S n mw hmw' hC (gT i.hat)) (gT (Y \ i.hat))),
        rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (WalkFamilies.pt hG U' (w' l')) (AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) A) b.val =
          Ad (u (BlockFormDirichlet.LayerBump.initialFine (TT) b.val))
            (rowsQ S n mw hmw' hC hG O.σ.cset O.σ.bset rM g (WalkFamilies.pt hG U₁ (w l)) A b.val))
    {Y : Finset (scaleGrid S n).Idx} (hY : Cubes.IsConn Y) {A : Fd N S n} (hA : A ∈ SmallFd G (S₀ S n Sb Y) t) :
    createdPot O U' w' g T f hT X' Y l' (AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) A) = createdPot O U₁ w g T f hT X' Y l A := by
  unfold createdPot
  split_ifs with hX
  swap
  · rfl
  have s1 := h.setting l hl Y hY hX A hA
  have hA' : AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) A ∈ SmallFd G (S₀ S n Sb Y) t :=
    smallFd_adF (u := u ∘ SFCov.ups (hS S) S.mT S.k n) (fun x => hu _) hA
  have s2 := h'.setting l' hl' Y hY hX _ hA'
  rw [hV] at s2
  -- the transform as a quadruple
  obtain ⟨q, hq⟩ : ∃ q, q = WalkFamilies.pt hG U₁ (w l) := ⟨_, rfl⟩
  have hvq : LieCQuad G ((0 : Form1 N (SequenceAverages.N0 (TT))), (q.gauge u).K, (q.gauge u).ψ, (q.gauge u).p) := by
    rw [hq]
    have h1 := lieCQuad_liftQ hG (w l)
    exact ⟨fun _ _ => (G.lieCSubmodule hG).zero_mem, fun μ ν x => GaugeGroup.Ad_mem_lieC hG (hle (hu x)) (h1.2.1 μ ν x),
      fun x => GaugeGroup.Ad_mem_lieC hG (hle (hu x)) (h1.2.2.1 x), fun μ x => GaugeGroup.Ad_mem_lieC hG (hle (hu x)) (h1.2.2.2 μ x)⟩
  have hsk : ∀ μ ν x, (q.gauge u).K μ ν x = -(q.gauge u).K ν μ x := fun μ ν x => by
    show Ad (u x) (q.K μ ν x) = -Ad (u x) (q.K ν μ x)
    have h1 : q.K μ ν x = -q.K ν μ x := by rw [hq]; exact h.skew l hl μ ν x
    rw [h1, Ad, Ad, Matrix.mul_neg, Matrix.neg_mul]
  have hsub : ∀ {x}, (TT).ef x ∈ gset S n Y → (TT).ef x ∈ gset S (n + 1) X' := fun {x} hx =>
    (gset_subset_iff hj).2 hX (gset_enlarge_subset hj Y ((gset_subset_iff hj.le).2 (Cubes.subset_enlargeIter 3 Y) hx))
  have hdom : ∀ i : FinerIdx hj.le, i.hat ⊆ Y → ∀ {x : Site (SequenceAverages.N0 S)}, x ∈ RetainedSmallField.fineSet S i.dom →
      x ∈ (TT).ef ⁻¹' gset S (n + 1) X' := fun i hi x hx => i.dom_subset_coarse ((coarseSet_mono hi).trans hX) hx
  have e := s1.pairPot_gauge_real (ϱ' := fun i => ϱ i.1 * Real.exp (-(κ * i.size))) (Ug := (q.gauge u).U) (vg := (0, (q.gauge u).K, (q.gauge u).ψ, (q.gauge u).p)) hκ
    s2.term s2.data hP hP' hinv hvq hsk hu (fun x => hle (hu x)) (by rw [quad_eq_move, hq]; rfl)
    (by rw [quad_eq_move, hq]; exact (hEq.mono fun x hx => hsub hx).symm) (h16 Y hY hX A hA) (hrow Y hY hX A hA)
    (fun i hi hiY μ x hx => (hEq.2.1 μ x (hdom i hiY hx.1) (hdom i hiY hx.2)).1)
    (fun i hi hiY μ x hx => (quadJ_eqOn hEq (isInteriorBond_mono (fun x hx => hdom i hiY hx) hx)).trans
      (congrFun (congrFun (WalkFamilies.J_gauge (S := TT) (WalkFamilies.pt hG U₁ (w l)) u) μ) x))
  exact e

variable [NormedAddCommGroup Pr] [NormedSpace ℂ Pr] [NormedAddCommGroup Pr'] [NormedSpace ℂ Pr'] [FiniteDimensional ℂ Pr]
  [FiniteDimensional ℂ Pr'] {Fa : ActNums} {γa CD : ℝ} (𝒮 : ActStep hG rM Fa hj hmw' hC γa CD)
  {Λ : Finset (scaleGrid S (n + 1)).Idx} {Gm Gm' : Type*} {E₀ εV εV' εW : ℝ}

/-- **`cor:step-r-invariance`(i)**: the new terms at `q'` and at `q`, where `q'` represents on `X'` the same pair as the transform `q^u` by a
gauge transformation with values in `G`. The two systems of data have the same cut-offs, functions of the norms, and potentials with
`𝐕(Y; q', Ad_uA) = 𝐕(Y; q, A)` and `𝐕_𝐑(Y; q', Ad_uA) = 𝐕_𝐑(Y; q, A)` (`CreatedSetting.createdPot_gauge`). For `u = 1` this is the locality
of the new term. -/
theorem createdTerm_gauge (hRX : 32 * S.L ≤ Fa.RX + 9) (hle : G.carrier ≤ G.complexified) (hSb : Sb ⊆ bStarO S n) (ht : 0 < t)
    (d₁ : FluctData G S n Λ Sb 𝓛' ℂ Gm' κ E₀ εV (5 / 3 * t)) (d₂ : FluctData G S n Λ Sb 𝓛 ℂ Gm κ E₀ εV (5 / 3 * t))
    (hsh₁ : ∀ μ : Fd N S n, (∀ κ y, μ κ y ∈ G.lie) → (∀ κ y, ‖μ κ y‖ ≤ 1 / 3 * t) → d₁.ShiftBd μ (1 / 2 * εV'))
    (hsh₂ : ∀ μ : Fd N S n, (∀ κ y, μ κ y ∈ G.lie) → (∀ κ y, ‖μ κ y‖ ≤ 1 / 3 * t) → d₂.ShiftBd μ (1 / 2 * εV'))
    (hT : ∀ i ∈ T, Cubes.IsConn i.2 ∧ ReadsOn i.dom (f i)) (hE₀ : 0 ≤ E₀) (hεW : 0 < εW) (hεWV : εW ≤ 1 / 2 * εV') (hεV' : 0 < εV')
    (hW₁ : IsFurther G Λ Sb 𝓛' κ E₀ εW (5 / 3 * t) (createdPot O U' w' g T f hT X'))
    (hW₂ : IsFurther G Λ Sb 𝓛 κ E₀ εW (5 / 3 * t) (createdPot O U₁ w g T f hT X')) (hu : ∀ x, u x ∈ G.carrier)
    (hχ : ∀ b, ∀ X ∈ G.lie, ∀ v ∈ G.carrier, d₁.χ b (Ad v X) = d₂.χ b X) {l : Pr} {l' : Pr'}
    (hV : ∀ Y, Cubes.IsConn Y → coarseSet S hj Y ⊆ X' → ∀ A ∈ SmallFd G (S₀ S n Sb Y) (5 / 3 * t),
      d₁.V Y l' (AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) A) = d₂.V Y l A)
    (hVR : ∀ Y, Cubes.IsConn Y → coarseSet S hj Y ⊆ X' → ∀ A ∈ SmallFd G (S₀ S n Sb Y) (5 / 3 * t),
      createdPot O U' w' g T f hT X' Y l' (AdF (u ∘ SFCov.ups (hS S) S.mT S.k n) A) = createdPot O U₁ w g T f hT X' Y l A)
    (hq : WalkFamilies.Admissible 𝒮.hD Fa.RW (Fa.dom G γa (T := TT) n (hM := 𝒮.hM) (hR := 𝒮.hR)) (𝒮.Zm X') (WalkFamilies.pt hG U₁ (w l)))
    (hs : 𝒮.SamePair X' ((WalkFamilies.pt hG U₁ (w l)).gauge u) (WalkFamilies.pt hG U' (w' l'))) :
    createdTerm 𝒮 (d₁.addW hsh₁ hW₁ hE₀ hεW hεWV hεV') d₁ U' w' X' l' =
      createdTerm 𝒮 (d₂.addW hsh₂ hW₂ hE₀ hεW hεWV hεV') d₂ U₁ w X' l := by
  have ht' : 0 < 5 / 3 * t := by linarith only [ht]
  obtain ⟨a1, -, a3, -⟩ := addW_fields d₁ hsh₁ hW₁ hE₀ hεW hεWV hεV'
  obtain ⟨b1, -, b3, -⟩ := addW_fields d₂ hsh₂ hW₂ hE₀ hεW hεWV hεV'
  unfold createdTerm
  generalize d₁.addW hsh₁ hW₁ hE₀ hεW hεWV hεV' = e₁ at a1 a3 ⊢
  generalize d₂.addW hsh₂ hW₂ hE₀ hεW hεWV hεV' = e₂ at b1 b3 ⊢
  have h1 := Em_zero_gauge 𝒮 hRX hle hSb ht' e₁ e₂ hu (by rw [a1, b1]; exact hχ) (l₁ := l') (l₂ := l) (X' := X')
    (fun Y hY hYX A hA => by rw [a3, b3, hV Y hY hYX A hA, hVR Y hY hYX A hA]) hq hs
  have h2 := Em_zero_gauge 𝒮 hRX hle hSb ht' d₁ d₂ hu hχ (l₁ := l') (l₂ := l) (X' := X') hV hq hs
  rw [h1, h2]

end Created

end CoreLean.WilsonLoop

end
