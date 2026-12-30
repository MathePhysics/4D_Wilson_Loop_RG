module

public import CoreLean.WilsonLoop.Core.FinerPointSum
public import CoreLean.WilsonLoop.Core.MovedPairForms
public import CoreLean.WilsonLoop.Core.PairCurrentAnalytic
public import CoreLean.WilsonLoop.Core.StepRelativeRate

/-!
# The second family on a complex line

Core (`BALABAN_CORE.tex`), `lem:lumped-oscillation`, part (3) and `prop:lower-scale-chain`, case (c).
A term on the smaller grid has a fourth power of the ratio of spacings.
This pays for the number of base points in a block of the last layer.
-/

@[expose] public section

open Finset Filter
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational
  MultiscaleAverages LatticePaths RelativeAverage WalkLocal PairConcrete WalkFamilies WalkBridge
  RetainedSmallField SequenceOperators Cubes CubeGrid

namespace LumpedOscillation

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput}
  {ι : Type*} [Fintype ι] {Ω : Set (ι → ℂ)} {S : SeqDom} {n : ℕ} {hn : n ≤ S.k}

/-- The complex analogue of the estimate at one real configuration
(`TrivTerm.norm_real_sub_le`). Holomorphy is needed only on the given
family. Gauge invariance enters at its real parameters. -/
theorem norm_finer_complex_sub_le {i : FinerIdx hn}
    (hi : Cubes.IsConn i.2) (h1i : 1 ≤ (i.1 : ℕ)) (hL : 3 ≤ S.L) (hjn : (i.1 : ℕ) < n)
    (hsimple : G.IsSimple) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    {w₀ : QWeights} {Λ : ℝ} (hΛ : 0 ≤ Λ) (hw₀ : w₀.Le N Λ)
    {𝔇 : Set (Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S))}
    {f : Config N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) → ℂ} {ϱ : ℝ}
    (hf : TrivTerm hG i.dom i.1 β w₀ 𝔇 f ϱ) {T : ℝ} (hT : 0 < T) (hT1 : T ≤ 1)
    {U : Config N (SequenceAverages.N0 S)}
    (hgauge : finerLam S * (1 + i.size) ≤ (S.L : ℝ) ^ S.mM / 2 * (S.L : ℝ) ^ (n - i.1) →
      (∀ q : (stepGrid S hn).Idx, (∃ x ∈ fineSet S i.dom, (stepGrid S hn).cubeOf x ∈ octant q) →
        ∃ v A, GaugeOn G S (gset S n (octant q)) n T U v A) ∧
      ∀ μ x, IsInteriorBond S (fineSet S i.dom) μ x →
        sp S.L S.k n ^ 3 * ‖current (aC S) hG U μ x‖ ≤ T)
    (ho : IsOpen Ω) (hc : Convex ℝ Ω) (hst : ∀ w ∈ Ω, star w ∈ Ω)
    {A : (ι → ℂ) → Form1 N (SequenceAverages.N0 S)}
    (ha : ∀ w ∈ Ω, ∀ μ x, AnalyticAt ℂ (fun w ↦ A w μ x) w)
    (hl : ∀ w ∈ Ω, ∀ μ x, A w μ x ∈ G.lieC)
    (hr : ∀ w ∈ Ω, star w = w → ∀ μ x, A w μ x ∈ G.lie)
    (hb : ∀ w ∈ Ω, FieldBounds S i.dom n U β (T / 2) (A w))
    (hfa : AnalyticOnNhd ℂ (fun w ↦ f (movePair hG U (A w))) Ω)
    (hm : ∀ w ∈ Ω, star w = w → movePair hG U (A w) ∈ 𝔇)
    {w : ι → ℂ} (hw : w ∈ Ω) (hval : ‖f (movePair hG U (A w))‖ ≤ ϱ) :
    ‖f (movePair hG U (A w)) - f (1, 0)‖ ≤ ϱ * ((1 + i.size) ^ 4 /
      ((S.L : ℝ) ^ (n - i.1)) ^ 4 * finerConst Λ (finerLam S) T ((S.L : ℝ) ^ S.mM / 2)) := by
  have hϱ := (norm_nonneg _).trans hval
  have h₁ : ‖f (1, 0)‖ ≤ ϱ := by
    have hz := hf.bound 0 (by rw [map_zero]; exact one_pos)
    rwa [second_zero] at hz
  have hL' : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  refine le_of_finer_conditions hΛ (finerLam_pos S).le hT.le
    (half_pos (zero_lt_one.trans_le (one_le_M S))) i.size_nonneg (one_le_pow₀ hL') hϱ
    ((norm_sub_le ..).trans (by rw [two_mul]; exact add_le_add hval h₁)) ?_
  intro k₁ k₂ k₃
  obtain ⟨hg,hJ⟩ := hgauge k₃
  obtain ⟨δ,x₀,crd,v,A₀,hδ,hδ',hbox,hv⟩ := i.exists_box hi h1i hL hjn k₃ hg
  have hcond : FinerCond S i.1 n δ Λ T :=
    ⟨hT,hT1,(mul_le_mul_of_nonneg_right hδ' (by positivity)).trans k₁,
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ' (by positivity))
        (by positivity)).trans k₂⟩
  refine (hf.movePair_le hsimple hjn.le hn hβ0 hβ1 hw₀ hbox hv hJ le_rfl le_rfl
    (ts := T / 2) (by linarith only) hcond ho hc hst ha hl hr hb hfa hm hw).trans ?_
  gcongr

variable {C : CubeSystem} {R : ℕ} [NeZero R] {D : DomainSeq C.toScales C.eM C.eM_le_mT R}
  {j : ℕ} {hj : j ≤ C.k} {c : CubeGrid C.size} {E : RegularFamily N (C.pi j hj) c}
  {𝔒 : PairSetsOver N (C.pi j hj)} {E₀ κ : ℝ}

omit [NeZero N] in
/-- Analyticity on a family of moves over the same gauge field, by the
holomorphy clause of the second family in `def:derived-terms`. -/
theorem analyticOnNhd_secondFamily_move (hE : E.IsRegularAlong G 𝔒 E₀ κ)
    {X : Finset (C.pi j hj).Idx} (hX : X ∈ Cubes.domains (C.pi j hj).num)
    {z : c.Idx} (hz : z ∈ c.pointsIn ((C.pi j hj).unionSites X)) (ho : IsOpen Ω)
    {U : Config N (SequenceAverages.N0 D.toSeqDom)} (hU : ∀ μ x, U μ x ∈ G.complexified)
    {A : (ι → ℂ) → Form1 N (SequenceAverages.N0 D.toSeqDom)}
    (ha : ∀ w ∈ Ω, ∀ μ x, AnalyticAt ℂ (fun w ↦ A w μ x) w)
    (hl : ∀ w ∈ Ω, ∀ μ x, A w μ x ∈ G.lieC)
    {V : Config N C.size}
    (hm : ∀ w ∈ Ω, (D.pairAt ((C.pi j hj).unionSites X) (movePair hG U (A w)), V) ∈ 𝔒 X) :
    AnalyticOnNhd ℂ (fun w ↦ E X (D.pairAt ((C.pi j hj).unionSites X)
      (movePair hG U (A w))) z) Ω := by
  intro w hw
  refine HolomorphicAlongFamilies.analyticAt_comp (hE.holomorphicAlong X hX z hz V)
    (ψ := fun u ↦ D.pairAt ((C.pi j hj).unionSites X) (movePair hG U (A u))) ?_ ?_
  · refine (ho.eventually_mem hw).mono fun u hu ↦ AnalyticAt.differentiableAt ?_
    have hcfg : ∀ μ x, AnalyticAt ℂ (fun u ↦
        (expMul (aC D.toSeqDom) (A u) U μ x : Matrix (Fin N) (Fin N) ℂ)) u :=
      fun μ x ↦ analyticAt_expMul (ha u hu μ x) analyticAt_const
    have hJ := analyticAt_current (aC D.toSeqDom) hG hcfg
    exact AnalyticAt.prod (AnalyticAt.pi fun _ ↦ hcfg _ _)
      (AnalyticAt.pi fun _ ↦ analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hJ _) _)
  · refine (ho.eventually_mem hw).mono fun u hu ↦ ⟨hm u hu, ?_⟩
    have hcfg : ∀ μ x, expMul (aC D.toSeqDom) (A u) U μ x ∈ G.complexified :=
      expMul_mem_complexified hG hU (hl u hu)
    exact fun _ ↦ ⟨hcfg _ _, current_mem_lieC (aC D.toSeqDom) hG hcfg _ _⟩

/-- Sum over the domains of a base point. The hypothesis at the trivial pair
is `RegularFamily.IsRegularAlong.trivTerm`. The gauge and current bounds are
the local hypotheses of `TrivTerm.norm_real_sub_le`. -/
theorem norm_sum_secondFamily_complex_le (hE : E.IsRegularAlong G 𝔒 E₀ κ)
    (hsimple : G.IsSimple) (hL : 3 ≤ C.L) (hκ : kappaC + 1 ≤ κ) (hE₀ : 0 ≤ E₀)
    {p : ℕ} (hp : p ≤ C.k) (h1j : 1 ≤ j) (hjp : j < p)
    {β T Λ : ℝ} (hβ : 0 ≤ β) (hβ' : β ≤ 1) (hT : 0 < T) (hT' : T ≤ 1) (hΛ : 0 ≤ Λ)
    {w₀ : QWeights} (hw₀ : w₀.Le N Λ)
    (ho : IsOpen Ω) (hc : Convex ℝ Ω) (hst : ∀ w ∈ Ω, star w ∈ Ω)
    {U : Config N (SequenceAverages.N0 D.toSeqDom)} (hU : ∀ μ x, U μ x ∈ G.complexified)
    {A : (ι → ℂ) → Form1 N (SequenceAverages.N0 D.toSeqDom)}
    (ha : ∀ w ∈ Ω, ∀ μ x, AnalyticAt ℂ (fun w ↦ A w μ x) w)
    (hl : ∀ w ∈ Ω, ∀ μ x, A w μ x ∈ G.lieC)
    (hr : ∀ w ∈ Ω, star w = w → ∀ μ x, A w μ x ∈ G.lie)
    {z : c.Idx} {s : Finset (Finset (C.pi j hj).Idx)}
    (hs : ∀ X ∈ s, X ∈ Cubes.domains (C.pi j hj).num ∧ z ∈ c.pointsIn ((C.pi j hj).unionSites X))
    (hm : ∀ X ∈ s, ∃ V, ∀ w ∈ Ω, (D.pairAt ((C.pi j hj).unionSites X)
      (movePair hG U (A w)), V) ∈ 𝔒 X) {w : ι → ℂ} (hw : w ∈ Ω) :
    let S := D.toSeqDom
    (∀ X ∈ s, let i : FinerIdx (S := S) hp := ⟨⟨j, by omega⟩, X⟩
      TrivTerm hG i.dom j β w₀ {q | D.pairAt ((C.pi j hj).unionSites X) q ∈ overPairs 𝔒 X}
        (fun q ↦ E X (D.pairAt ((C.pi j hj).unionSites X) q) z)
        (E₀ * Real.exp (-κ * (C.pi j hj).linSize X)) ∧
      (∀ u ∈ Ω, FieldBounds S i.dom p U β (T / 2) (A u)) ∧
      (finerLam S * (1 + i.size) ≤ (S.L : ℝ) ^ S.mM / 2 * (S.L : ℝ) ^ (p - j) →
        (∀ q : (stepGrid S hp).Idx, (∃ x ∈ fineSet S i.dom, (stepGrid S hp).cubeOf x ∈ octant q) →
          ∃ v F, GaugeOn G S (gset S p (octant q)) p T U v F) ∧
        ∀ μ x, IsInteriorBond S (fineSet S i.dom) μ x →
          sp S.L S.k p ^ 3 * ‖current (aC S) hG U μ x‖ ≤ T)) →
    ‖∑ X ∈ s, (E X (D.pairAt ((C.pi j hj).unionSites X) (movePair hG U (A w))) z -
      E X .trivial z)‖ ≤ E₀ * (finerConst Λ (finerLam S) T ((S.L : ℝ) ^ S.mM / 2) /
      ((C.L : ℝ) ^ (p - j)) ^ 4) * (24 * Real.exp 1 * PolymerGrid.D7) := by
  intro S h
  have hK : 0 ≤ finerConst Λ (finerLam S) T ((S.L : ℝ) ^ S.mM / 2) := finerConst_nonneg
  refine norm_sum_domains_le hκ (by positivity) hs ?_
  intro X hX
  obtain ⟨hXd,hz⟩ := hs X hX
  obtain ⟨V,hV⟩ := hm X hX
  obtain ⟨ht,hb,hg⟩ := h X hX
  let i : FinerIdx (S := S) hp := ⟨⟨j, by omega⟩, X⟩
  have hsz : i.size = (C.pi j hj).linSize X := by
    refine (CubeGrid.linSize_eq_size (FinerIdx.grid (S := D.toSeqDom) hp ⟨j, hjp.trans (Nat.lt_succ_self p)⟩) (Cubes.mem_domains.1 hXd)).trans
      (Eq.trans ?_ (CubeGrid.linSize_eq_size (C.pi j hj) (Cubes.mem_domains.1 hXd)).symm)
    congr 1
  have hva := analyticOnNhd_secondFamily_move (D := D) (hG := hG) hE hXd hz ho hU ha hl hV
  have hh := norm_finer_complex_sub_le (S := D.toSeqDom) (hn := hp) (i := i) (Cubes.mem_domains.1 hXd) h1j hL hjp
    hsimple hβ hβ' hΛ hw₀ ht hT hT' hg ho hc hst ha hl hr hb hva
    (fun u hu _ ↦ ⟨V,hV u hu⟩) hw (hE.norm_le X hXd z hz _ ⟨V,hV _ hw⟩)
  rw [hsz] at hh
  refine hh.trans_eq ?_
  change E₀ * Real.exp (-κ * (C.pi j hj).linSize X) * ((1 + (C.pi j hj).linSize X) ^ 4 /
    ((C.L : ℝ) ^ (p - j)) ^ 4 * finerConst Λ (finerLam S) T ((S.L : ℝ) ^ S.mM / 2)) = _
  ring

/-- The sum over the points of the cells in the last layer. The cancellation
of the two fourth powers precedes the sum over the couplings. -/
theorem sum_second_scales_le {s : StepNumbers} {a : ThresholdData} (hs : s.IsAdmissible a C)
    (hγ : a.γ ≤ 1) {κ₀ B : ℝ} (hκ₀ : 8 < κ₀) (hB : 0 ≤ B)
    (hn : n ≤ C.k) (Y : Finset (C.pi n hn).Idx)
    (T : ∀ j : Fin n, Finset (C.cells (j + 1) (j.2.trans_le hn)).Idx)
    (v : ∀ j : Fin n, (C.cells (j + 1) (j.2.trans_le hn)).Idx → ℂ)
    (hT : ∀ j, T j ⊆ (C.cells (j + 1) (j.2.trans_le hn)).pointsIn ((C.pi n hn).unionSites Y))
    (hv : ∀ j, ∀ z ∈ T j, ‖v j z‖ ≤ B * s.ĝ (j + 1) ^ (κ₀ - 6) /
      ((C.L : ℝ) ^ (n - (j + 1))) ^ 4) :
    ‖∑ j, ∑ z ∈ T j, v j z‖ ≤ #Y * (C.M : ℝ) ^ 4 * B * scaleSum a.cg (κ₀ - 6) := by
  have h₁ := hs.sum_rpow_le hγ (p := κ₀ - 6) (by linarith only [hκ₀]) hn
  refine (norm_sum_le ..).trans (le_trans ?_ (mul_le_mul_of_nonneg_left h₁ (by positivity)))
  rw [mul_sum]
  refine sum_le_sum_of_injOn (fun j : Fin n ↦ j.val + 1)
    (fun j _ k _ e ↦ Fin.ext (Nat.add_right_cancel e)) ?_ ?_ ?_
  · intro j hj
    obtain ⟨i,_,rfl⟩ := mem_image.1 hj
    exact mem_Icc.2 ⟨Nat.succ_pos _, i.isLt⟩
  · intro j _
    have hg := hs.ĝ_pos _ (j.2.trans_le hn)
    have hcard := card_le_card (hT j)
    rw [card_pointsIn_unionSites ((C.cells_side_dvd_pi _).trans (C.pi_side_dvd_pi_of_le j.2 hn)),
      C.pi_side, Scales.cells_side, show C.M * C.L ^ n / C.L ^ (j.val + 1) =
        C.M * C.L ^ (n - (j.val + 1)) by
          conv_lhs => lhs; rhs; rw [← Nat.sub_add_cancel j.2, pow_add]
          rw [← mul_assoc, Nat.mul_div_cancel _ (pow_pos C.L_pos _)]] at hcard
    have hc : (#(T j) : ℝ) ≤ #Y * ((C.M : ℝ) * (C.L : ℝ) ^ (n - (j.val + 1))) ^ 4 :=
      by exact_mod_cast hcard
    refine (norm_sum_le ..).trans ((sum_le_card_nsmul _ _ _ (hv j)).trans ?_)
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq ?_
    have := C.L_pos
    field_simp
  · intro j hj _
    have := hs.ĝ_pos _ ((mem_Icc.1 hj).2.trans hn)
    positivity

end LumpedOscillation

end CoreLean.WilsonLoop

end
