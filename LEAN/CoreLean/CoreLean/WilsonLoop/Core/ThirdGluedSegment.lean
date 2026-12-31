module

public import CoreLean.WilsonLoop.Core.GluedFamilyRegular
public import CoreLean.WilsonLoop.Core.JoinedPairs
public import CoreLean.WilsonLoop.Lattice.CurrentAnalytic
public import CoreLean.WilsonLoop.Lattice.CurrentLie
public import CoreLean.WilsonLoop.Lattice.GaugeTransformMem
public import CoreLean.WilsonLoop.Core.TrivialBackgroundField

/-!
# Gluing along the segment

Core `prop:third-pair` and `prop:membership-chain`. The comparisons give bounds
on the imaginary segment. Holomorphy of the two configurations there and
reality near zero allow the two cut-offs to be used without bounds on a
complex neighbourhood of the segment.
-/

@[expose] public section

open Filter
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.ZoneSetup

open Lattices SeqDom SequenceAverages SequenceOperators Transports LatticePaths LatticeKappa Blocks
  WalkLocal PairConcrete RetainedSmallField RetainedVariational RetainedGauge PairTerms

variable {C : CubeSystem} {he : C.eM ≤ C.mT} {R : ℕ} [NeZero R]
  {D : DomainSeq C.toScales C.eM he R} {N : ℕ} {G : GaugeGroup N}
  {P : ZoneSetup D G} {V : ℂ → Values N C.size} {B : Values N C.size} {z : ℂ}

variable [NeZero N]

private theorem segmentBond {b : Fin 4 × Site C.size} {Y : Finset (Site C.size)}
    {X : Finset (Site C.size)} (hb : b ∈ bondsIn X) (h : siteNbhd {b.2} 2 ∩ X ⊆ Y) : b ∈ bondsIn Y :=
  mem_bondsIn.2 ⟨h (Finset.mem_inter.2 ⟨subset_siteNbhd _ _ (Finset.mem_singleton_self _), (mem_bondsIn.1 hb).1⟩),
    h (Finset.mem_inter.2 ⟨mem_siteNbhd.2 ⟨_, Finset.mem_singleton_self _, (dinf_add_unit _ _).trans (by decide)⟩, (mem_bondsIn.1 hb).2⟩)⟩

/-- The two logarithms at an outer bond of `eq:third-pair`. -/
private def segmentTwist (P : ZoneSetup D G) (B : Values N C.size)
    (b : Fin 4 × Site C.size) : Prop :=
  ‖P.exponentForm B b.2‖ + ‖Ad (B.Wo b.1 b.2) (P.exponentForm B (b.2 + unit _ b.1))‖ < 1 / 10 ∧
    C.spacing 0 * ‖twistField (C.spacing 0) B.Wo (P.exponentForm B) b.1 b.2‖ +
      C.spacing 0 * ‖B.Ao b.1 b.2‖ < 1 / 10

omit [NeZero N] in
private theorem segmentSmall (H : P.Inputs B) {b : Fin 4 × Site C.size}
    (hb : b ∈ bondsIn P.O) : segmentTwist P B b :=
  ZoneRep.zoneSmall D P.zero H.outer (fun i ↦
    (mul_le_of_le_one_left (P.small i).1 (P.outer.factor i).2).trans
      ((P.small i).2.trans (by norm_num))) (fun i ↦ (P.twist i).2)
    (H.twistSize (Finset.Subset.refl _)) hb

/-- The analyticity assertions used before gluing the second forms in
`prop:membership-chain`. In particular the current in the outer remainder
is the current of the outer configuration, evaluated before the twist. -/
theorem joinedAt (H : P.Inputs (V z))
    (hv : ∀ x ∈ P.E, AnalyticAt ℂ (fun t ↦ ((V t).v x : Matrix (Fin N) (Fin N) ℂ)) z)
    (ho : ∀ μ x, AnalyticAt ℂ (fun t ↦ ((V t).Wo μ x : Matrix (Fin N) (Fin N) ℂ)) z)
    (hi : ∀ μ x, AnalyticAt ℂ (fun t ↦ ((V t).Wi μ x : Matrix (Fin N) (Fin N) ℂ)) z)
    (hAo : ∀ b ∈ bondsIn P.O, AnalyticAt ℂ (fun t ↦ (V t).Ao b.1 b.2) z)
    (hAi : ∀ b ∈ bondsIn P.I, AnalyticAt ℂ (fun t ↦ (V t).Ai b.1 b.2) z)
    (hK : ∀ x μ ν, plaqCorners x μ ν ⊆ P.O →
      AnalyticAt ℂ (fun t ↦ (V t).Fo.offDiag.K μ ν x) z)
    (hψ : ∀ x ∈ P.O, AnalyticAt ℂ (fun t ↦ (V t).Fo.offDiag.ψ x) z) :
    (∀ μ x, AnalyticAt ℂ (fun t ↦ (P.joined (V t) μ x : Matrix (Fin N) (Fin N) ℂ)) z) ∧
    (∀ b ∈ bondsIn P.X, AnalyticAt ℂ (fun t ↦ P.joinedFirst (V t) b.1 b.2) z) ∧
    (∀ x μ ν, plaqCorners x μ ν ⊆ P.O →
      AnalyticAt ℂ (fun t ↦ (P.second (V t)).offDiag.K μ ν x) z) ∧
    (∀ x ∈ P.O, AnalyticAt ℂ (fun t ↦ (P.second (V t)).offDiag.ψ x) z) ∧
    ∀ b ∈ innerBondsIn P.O, AnalyticAt ℂ (fun t ↦ (P.second (V t)).offDiag.p b.1 b.2) z := by
  have hu := H.analyticAt_exponentForm (V := V) hv
  have ht (x) : AnalyticAt ℂ
      (fun t ↦ (zoneTransition (P.exponentForm (V t)) x : Matrix (Fin N) (Fin N) ℂ)) z :=
    analyticAt_expU (hu x) Complex.I
  have had (x) {f : ℂ → Matrix (Fin N) (Fin N) ℂ} (hf : AnalyticAt ℂ f z) :
      AnalyticAt ℂ (fun t ↦ Ad (zoneTransition (P.exponentForm (V t)) x) (f t)) z :=
    SFBounds.Ad_analyticAt (W := fun t ↦ zoneTransition (P.exponentForm (V t)) x) (ht x) hf
  simp only [second_offDiag]
  refine ⟨?_, ?_, fun x μ ν hp ↦ had x (hK x μ ν hp), fun x hx ↦ had x (hψ x hx), ?_⟩
  · intro μ x
    by_cases hb : (μ,x) ∈ bondsIn P.I
    · simp only [joined, ite_eq_left hb]
      exact hi μ x
    · simp only [joined, ite_eq_right hb]
      exact Config.analyticAt_gauge_apply_of_analyticAt (U := fun t ↦ (V t).Wo)
        (u := fun t ↦ zoneTransition (P.exponentForm (V t))) ho ht μ x
  · intro b hb
    have hx := (mem_bondsIn.1 hb).1
    by_cases he : P.θ b.2 = 0
    · have hbo := segmentBond (b := b) hb (P.nearO _ hx (by rw [he]; norm_num))
      simp only [joinedFirst, ite_eq_left he]
      exact analyticAt_twistedFirst (b := b) (W := fun t ↦ (V t).Wo) (A := fun t ↦ (V t).Ao)
        (u := fun t ↦ P.exponentForm (V t)) (C.spacing_pos 0) (ho _ _) (hAo b hbo)
        hu (segmentSmall H hbo)
    · simp only [joinedFirst, ite_eq_right he]
      exact hAi b (segmentBond hb (P.nearI _ hx he))
  · intro b hb
    have hJ := analyticAt_current (U := fun t ↦ (V t).Wo) (C.spacing 0 : ℂ) P.lie ho
    exact analyticAt_twistedSecond_p (u := fun t ↦ P.exponentForm (V t))
      (J := fun t ↦ P.entry (V t).Wo) (F := fun t ↦ (V t).Fo.offDiag) (C.spacing 0) P.U hb hu
      (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hJ b.1) b.2) hK hψ

/-- Reality near zero in `prop:third-pair`. The size estimates at zero give
strict chart inequalities which persist along the real axis. -/
theorem joinedNear (H : P.Inputs (V 0))
    (hv : ∀ x ∈ P.E, AnalyticAt ℂ (fun t ↦ ((V t).v x : Matrix (Fin N) (Fin N) ℂ)) 0)
    (ho : ∀ μ x, AnalyticAt ℂ (fun t ↦ ((V t).Wo μ x : Matrix (Fin N) (Fin N) ℂ)) 0)
    (hAo : ∀ b ∈ bondsIn P.O, AnalyticAt ℂ (fun t ↦ (V t).Ao b.1 b.2) 0)
    (hr : ∀ᶠ x : ℝ in 𝓝 0, IsGField G (V x).Wo ∧ IsGField G (V x).Wi ∧
      (∀ y ∈ P.E, (V x).v y ∈ G.carrier) ∧
      (∀ b ∈ bondsIn P.O, (V x).Ao b.1 b.2 ∈ G.lie) ∧
      (∀ b ∈ bondsIn P.I, (V x).Ai b.1 b.2 ∈ G.lie) ∧
      (∀ y μ ν, plaqCorners y μ ν ⊆ P.O → (V x).Fo.offDiag.K μ ν y ∈ G.lie) ∧
      ∀ y ∈ P.O, (V x).Fo.offDiag.ψ y ∈ G.lie) :
    ∀ᶠ x : ℝ in 𝓝 0, IsGField G (P.joined (V x)) ∧
      (∀ b ∈ bondsIn P.X, P.joinedFirst (V x) b.1 b.2 ∈ G.lie) ∧
      (∀ y μ ν, plaqCorners y μ ν ⊆ P.O → (P.second (V x)).offDiag.K μ ν y ∈ G.lie) ∧
      (∀ y ∈ P.O, (P.second (V x)).offDiag.ψ y ∈ G.lie) ∧
      ∀ b ∈ innerBondsIn P.O, (P.second (V x)).offDiag.p b.1 b.2 ∈ G.lie := by
  have hu := H.analyticAt_exponentForm (V := V) hv
  have hx : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝 0) (𝓝 0) :=
    Complex.continuous_ofReal.tendsto' 0 0 Complex.ofReal_zero
  have hs : ∀ᶠ z : ℂ in 𝓝 0, ∀ b ∈ bondsIn P.O, segmentTwist P (V z) b := by
    refine (eventually_all_finset _).2 fun b hb ↦ ?_
    have ht := segmentSmall H hb
    have had := SFBounds.Ad_analyticAt (W := fun t ↦ (V t).Wo b.1 b.2)
      (ho b.1 b.2) (hu (b.2 + unit _ b.1))
    have htw := analyticAt_twistField_of_analyticAt (a := C.spacing 0)
      (V := fun t ↦ (V t).Wo) (lam := fun t ↦ P.exponentForm (V t)) (μ := b.1)
      (hu b.2) (hu _) (ho b.1 b.2) (ht.1.trans (by linarith only [Real.log_two_gt_d9]))
    exact (((hu b.2).continuousAt.norm.add had.continuousAt.norm).eventually_lt_const ht.1).and
      (((htw.continuousAt.norm.const_mul _).add
        ((hAo b hb).continuousAt.norm.const_mul _)).eventually_lt_const ht.2)
  have hc : ∀ᶠ z : ℂ in 𝓝 0, ∀ y ∈ P.E, ‖((V z).v y : Matrix (Fin N) (Fin N) ℂ) - 1‖ < P.r :=
    (eventually_all_finset _).2 fun y hy ↦
      ((hv y hy).continuousAt.sub continuousAt_const).norm.eventually_lt_const (H.close y hy).2
  filter_upwards [hr, hx.eventually hs, hx.eventually hc] with x hreal hsmall hclose
  obtain ⟨hWo,hWi,hv',hAo',hAi',hK,hψ⟩ := hreal
  have hU : IsGField G P.U := by
    intro μ y
    have he := H.outer.real_mem μ (y.cast D.size_eq_N0)
    rwa [Config.cast_apply_cast] at he
  have hl (y) : P.exponentForm (V x) y ∈ G.lie := by
    apply G.smul_mem_lie
    by_cases hy : y ∈ P.E
    · rw [zoneLog, ite_eq_left hy]
      exact (P.chart.2 _ (P.complex (hv' y hy)) (hclose y hy)).2 (hv' y hy)
    · rw [zoneLog, ite_eq_right hy]
      exact G.zero_mem_lie
  have ht (y) : zoneTransition (P.exponentForm (V x)) y ∈ G.carrier :=
    GaugeGroup.expU_I_smul_mem (hl y)
  rw [second_offDiag]
  refine ⟨?_, ?_, fun y μ ν hp ↦ G.Ad_mem_lie (ht y) (hK y μ ν hp),
    fun y hy ↦ G.Ad_mem_lie (ht y) (hψ y hy), ?_⟩
  · intro μ y
    rw [joined]
    split
    · exact hWi μ y
    · exact Config.gauge_mem hWo ht μ y
  · intro b hb
    rw [joinedFirst]
    split_ifs with hz
    · have hbo := segmentBond (b := b) hb (P.nearO _ (mem_bondsIn.1 hb).1 (by rw [hz]; norm_num))
      exact twistedFirst_mem_lie (b := b) P.lie (C.spacing_pos 0)
        (hWo _ _) (hAo' b hbo) hl (hsmall b hbo)
    · exact hAi' b (segmentBond hb (P.nearI _ (mem_bondsIn.1 hb).1 hz))
  · intro b hb
    exact twistedSecond_p_mem_lie (J := P.entry (V x).Wo) (F := (V x).Fo.offDiag)
      P.lie (C.spacing 0) hU hb hl (current_mem_lie_of_isGField P.lie rfl hWo _ _) hK hψ

/-- The two forms multiplied by the cut-offs of `prop:membership-chain`.
The third form is fixed below by the current, independently of the values
assigned to either third form outside its own domain. -/
def joinedFlux (P : ZoneSetup D G) (B : Values N C.size) : SecondEntryForms N C.size :=
  ⟨fun μ ν x ↦ (P.θ x : ℂ) • B.Fi.offDiag.K μ ν x +
      ((1 - P.θ x : ℝ) : ℂ) • (P.second B).offDiag.K μ ν x,
    fun x ↦ (P.θ x : ℂ) • B.Fi.ψ x + ((1 - P.θ x : ℝ) : ℂ) • (P.second B).ψ x, 0⟩

/-- The forms of the joined family in the coordinates of `ChainJoined`. -/
def joinedBaseForms (P : ZoneSetup D G) (B : Values N C.size) : BaseForms N D.toSeqDom :=
  let F := (P.joinedFlux B).cast D.size_eq_N0
  let A := Form1.cast D.size_eq_N0 (P.joinedFirst B)
  let U := P.U.cast D.size_eq_N0
  let a := aC D.toSeqDom
  let J := current a P.lie ((P.joined B).cast D.size_eq_N0)
  ⟨A, F.K, F.ψ, J - Ds2 a U F.K - D0 a U F.ψ, A⟩

omit [NeZero N] in
private theorem segmentPlaq {x : Site C.size} {Y : Finset (Site C.size)}
    {X : Finset (Site C.size)} {μ ν : Fin 4} (hp : plaqCorners x μ ν ⊆ X) (h : siteNbhd {x} 2 ∩ X ⊆ Y) : plaqCorners x μ ν ⊆ Y := by
  have near {y} (hy : dinf y x ≤ 2) : y ∈ siteNbhd {x} 2 :=
    mem_siteNbhd.2 ⟨x, Finset.mem_singleton_self _, hy⟩
  exact (Finset.subset_inter (plaqCorners_subset_iff.2 ⟨near (by simp), near ((dinf_add_unit _ _).trans (by decide)),
    near ((dinf_add_unit _ _).trans (by decide)), near ((dinf_triangle _ (x + unit _ μ) _).trans
      (Nat.add_le_add (dinf_add_unit _ _) (dinf_add_unit _ _)))⟩) hp).trans h

omit [NeZero N] in
private theorem segmentMix {s : ℝ} {f g : ℂ → Matrix (Fin N) (Fin N) ℂ}
    (hf : s ≠ 0 → AnalyticAt ℂ f z) (hg : s ≠ 1 → AnalyticAt ℂ g z) :
    AnalyticAt ℂ (fun t ↦ (s : ℂ) • f t + ((1 - s : ℝ) : ℂ) • g t) z := by
  refine AnalyticAt.fun_add ?_ ?_
  · by_cases hs : s = 0
    · simp only [hs, Complex.ofReal_zero, zero_smul]
      exact analyticAt_const
    · exact (hf hs).fun_const_smul
  · by_cases hs : s = 1
    · simp only [hs, sub_self, Complex.ofReal_zero, zero_smul]
      exact analyticAt_const
    · exact (hg hs).fun_const_smul

omit [NeZero N] in
private theorem segmentMixReal (hG : G.LieInput) {s : ℝ} {f g : Matrix (Fin N) (Fin N) ℂ}
    (hf : s ≠ 0 → f ∈ G.lie) (hg : s ≠ 1 → g ∈ G.lie) :
    (s : ℂ) • f + ((1 - s : ℝ) : ℂ) • g ∈ G.lie := by
  refine hG.add_mem _ ?_ _ ?_
  · by_cases hs : s = 0
    · simpa [hs] using G.zero_mem_lie
    · exact G.smul_mem_lie (hf hs) _
  · by_cases hs : s = 1
    · simpa [hs] using G.zero_mem_lie
    · exact G.smul_mem_lie (hg hs) _

/-- The family clauses used by `StepFrame.isReadPair_of_family` and the
current identity of (E4). Holomorphy and reality only read the cells on
which the two original forms are defined. -/
theorem gluedSegment
    (h : ∀ y ∈ Set.Icc (-1 : ℝ) 1, P.Inputs (V (y * Complex.I)))
    (ha : ∀ y ∈ Set.Icc (-1 : ℝ) 1, let z := (y : ℂ) * Complex.I
      (∀ x ∈ P.E, AnalyticAt ℂ (fun t ↦ ((V t).v x : Matrix (Fin N) (Fin N) ℂ)) z) ∧
      (∀ μ x, AnalyticAt ℂ (fun t ↦ ((V t).Wo μ x : Matrix (Fin N) (Fin N) ℂ)) z) ∧
      (∀ μ x, AnalyticAt ℂ (fun t ↦ ((V t).Wi μ x : Matrix (Fin N) (Fin N) ℂ)) z) ∧
      (∀ b ∈ bondsIn P.O, AnalyticAt ℂ (fun t ↦ (V t).Ao b.1 b.2) z) ∧
      (∀ b ∈ bondsIn P.I, AnalyticAt ℂ (fun t ↦ (V t).Ai b.1 b.2) z) ∧
      (∀ x μ ν, plaqCorners x μ ν ⊆ P.O → AnalyticAt ℂ (fun t ↦ (V t).Fo.offDiag.K μ ν x) z) ∧
      (∀ x ∈ P.O, AnalyticAt ℂ (fun t ↦ (V t).Fo.ψ x) z) ∧
      (∀ x μ ν, plaqCorners x μ ν ⊆ P.I → AnalyticAt ℂ (fun t ↦ (V t).Fi.offDiag.K μ ν x) z) ∧
      ∀ x ∈ P.I, AnalyticAt ℂ (fun t ↦ (V t).Fi.ψ x) z)
    (hr : ∀ᶠ x : ℝ in 𝓝 0, IsGField G (V x).Wo ∧ IsGField G (V x).Wi ∧
      (∀ y ∈ P.E, (V x).v y ∈ G.carrier) ∧
      (∀ b ∈ bondsIn P.O, (V x).Ao b.1 b.2 ∈ G.lie) ∧
      (∀ b ∈ bondsIn P.I, (V x).Ai b.1 b.2 ∈ G.lie) ∧
      (∀ y μ ν, plaqCorners y μ ν ⊆ P.O → (V x).Fo.offDiag.K μ ν y ∈ G.lie) ∧
      (∀ y ∈ P.O, (V x).Fo.ψ y ∈ G.lie) ∧
      (∀ y μ ν, plaqCorners y μ ν ⊆ P.I → (V x).Fi.offDiag.K μ ν y ∈ G.lie) ∧
      ∀ y ∈ P.I, (V x).Fi.ψ y ∈ G.lie) :
    let W := fun z ↦ (P.joined (V z)).cast D.size_eq_N0
    let F := fun z ↦ P.joinedBaseForms (V z)
    let U := P.U.cast D.size_eq_N0
    (∀ y ∈ Set.Icc (-1 : ℝ) 1, ∀ μ x,
      AnalyticAt ℂ (fun z ↦ (W z μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I)) ∧
    (∀ y ∈ Set.Icc (-1 : ℝ) 1,
      FormsAnalyticAt (S := D.toSeqDom) (C.toTorus P.X) F (y * Complex.I)) ∧
    (∀ᶠ x : ℝ in 𝓝 0, (∀ μ y, W x μ y ∈ G.carrier) ∧
      FormsReal (S := D.toSeqDom) G (C.toTorus P.X) (F x)) ∧
    ∀ z μ x, current (aC D.toSeqDom) P.lie (W z) μ x =
      Ds2 (aC D.toSeqDom) U (F z).K μ x + D0 (aC D.toSeqDom) U (F z).ψ μ x + (F z).p μ x := by
  intro W F U
  have hX := D.ef_preimage_toTorus P.X
  have hsite := Site.cast_surjective D.size_eq_N0
  have hW (y : ℝ) (hy : y ∈ Set.Icc (-1 : ℝ) 1) (μ x) :
      AnalyticAt ℂ (fun z ↦ (W z μ x : Matrix (Fin N) (Fin N) ℂ)) (y * Complex.I) := by
    obtain ⟨hv,ho,hi,hAo,hAi,hK,hψ,-⟩ := ha y hy
    obtain ⟨x,rfl⟩ := hsite x
    simp only [W, Config.cast_apply_cast]
    exact (joinedAt (P := P) (V := V) (h y hy) hv ho hi hAo hAi hK hψ).1 _ _
  refine ⟨hW, ?_, ?_, ?_⟩
  · intro y hy
    let z := (y : ℂ) * Complex.I
    obtain ⟨hv,ho,hi,hAo,hAi,hK,hψ,hKi,hψi⟩ := ha y hy
    obtain ⟨-,hA,hKo,hψo,-⟩ := joinedAt (P := P) (V := V) (h y hy) hv ho hi hAo hAi hK hψ
    have hA' (μ x) (hx : x ∈ bondsOf (fineSet D.toSeqDom (C.toTorus P.X)) μ) :
        AnalyticAt ℂ (fun t ↦ (F t).A μ x) z := by
      obtain ⟨x,rfl⟩ := hsite x
      simp only [F, joinedBaseForms, Form1.cast_apply_cast]
      exact hA (μ,x) ((cast_mem_bondsOf_fineSet_iff hX).1 hx)
    have hK' (μ ν x) (_ : μ ≠ ν) (hx : PlaqIn (fineSet D.toSeqDom (C.toTorus P.X)) μ ν x) :
        AnalyticAt ℂ (fun t ↦ (F t).K μ ν x) z := by
      obtain ⟨x,rfl⟩ := hsite x
      have hp := (plaqIn_fineSet_cast_iff hX).1 hx
      have hx' := (plaqCorners_subset_iff.1 hp).1
      simp only [F, joinedBaseForms, SecondEntryForms.cast_K_apply_cast]
      exact segmentMix (s := P.θ x) (f := fun t ↦ (V t).Fi.offDiag.K μ ν x)
        (g := fun t ↦ (P.second (V t)).offDiag.K μ ν x)
        (fun hs ↦ hKi _ _ _ (segmentPlaq hp (P.nearI x hx' hs)))
        (fun hs ↦ hKo _ _ _ (segmentPlaq hp (P.nearO x hx' hs)))
    have hψ' (x) (hx : x ∈ fineSet D.toSeqDom (C.toTorus P.X)) :
        AnalyticAt ℂ (fun t ↦ (F t).ψ x) z := by
      obtain ⟨x,rfl⟩ := hsite x
      have hx' := D.ef_cast_mem_toTorus_iff.1 hx
      simp only [F, joinedBaseForms, SecondEntryForms.cast_ψ_apply_cast]
      have hmem := Finset.mem_inter.2 ⟨subset_siteNbhd _ 2 (Finset.mem_singleton_self x), hx'⟩
      exact segmentMix (s := P.θ x) (f := fun t ↦ (V t).Fi.ψ x)
        (g := fun t ↦ (P.second (V t)).ψ x)
        (fun hs ↦ hψi x (P.nearI x hx' hs hmem)) (fun hs ↦ hψo x (P.nearO x hx' hs hmem))
    refine ⟨hA',hK',hψ',?_,hA'⟩
    intro μ x hx
    have hd : AnalyticAt ℂ (fun t ↦ Ds2 (aC D.toSeqDom) U (F t).K μ x) z := by
      unfold Ds2
      refine Finset.analyticAt_fun_sum _ fun ν _ ↦ ?_
      split_ifs with hn
      · exact ((SFBounds.Ad_analyticAt (W := fun _ ↦ U.val ⟨x,ν,false⟩) analyticAt_const
          (hK' ν μ _ hn (plaqIn_swap (hx.2 ν hn).2))).fun_sub
            (hK' ν μ _ hn (plaqIn_swap (hx.2 ν hn).1))).fun_const_smul
      · exact analyticAt_const
    have h₀ : AnalyticAt ℂ (fun t ↦ D0 (aC D.toSeqDom) U (F t).ψ μ x) z :=
      ((SFBounds.Ad_analyticAt (W := fun _ ↦ U μ x) analyticAt_const
        (hψ' _ hx.1.2)).fun_sub (hψ' _ hx.1.1)).fun_const_smul
    have hJ := analyticAt_current (U := W) (aC D.toSeqDom) P.lie (hW y hy)
    exact ((analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hJ μ) x).fun_sub hd).fun_sub h₀
  · have h₀ := h 0 (by constructor <;> norm_num)
    have ha₀ := ha 0 (by constructor <;> norm_num)
    rw [Complex.ofReal_zero, zero_mul] at h₀ ha₀
    obtain ⟨hv,ho,-,hAo,-⟩ := ha₀
    have hnear := joinedNear (P := P) (V := V) h₀ hv ho hAo (by
      filter_upwards [hr] with x hx
      obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,-⟩ := hx
      exact ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩)
    have hU : IsGField G U := h₀.outer.real_mem
    filter_upwards [hr, hnear] with t ht hreal
    obtain ⟨-,-,-,-,-,-,-,hKi,hψi⟩ := ht
    obtain ⟨hW',hA,hKo,hψo,-⟩ := hreal
    have hWr : IsGField G (W t) := by
      intro μ x
      obtain ⟨x,rfl⟩ := hsite x
      simp only [W, Config.cast_apply_cast]
      exact hW' _ _
    have hA' (μ x) (hx : x ∈ bondsOf (fineSet D.toSeqDom (C.toTorus P.X)) μ) :
        (F t).A μ x ∈ G.lie := by
      obtain ⟨x,rfl⟩ := hsite x
      simp only [F, joinedBaseForms, Form1.cast_apply_cast]
      exact hA (μ,x) ((cast_mem_bondsOf_fineSet_iff hX).1 hx)
    have hK' (μ ν x) (_ : μ ≠ ν) (hx : PlaqIn (fineSet D.toSeqDom (C.toTorus P.X)) μ ν x) :
        (F t).K μ ν x ∈ G.lie := by
      obtain ⟨x,rfl⟩ := hsite x
      have hp := (plaqIn_fineSet_cast_iff hX).1 hx
      have hx' := (plaqCorners_subset_iff.1 hp).1
      simp only [F, joinedBaseForms, SecondEntryForms.cast_K_apply_cast]
      exact segmentMixReal P.lie (s := P.θ x)
        (fun hs ↦ hKi _ _ _ (segmentPlaq hp (P.nearI x hx' hs)))
        (fun hs ↦ hKo _ _ _ (segmentPlaq hp (P.nearO x hx' hs)))
    have hψ' (x) (hx : x ∈ fineSet D.toSeqDom (C.toTorus P.X)) : (F t).ψ x ∈ G.lie := by
      obtain ⟨x,rfl⟩ := hsite x
      have hx' := D.ef_cast_mem_toTorus_iff.1 hx
      simp only [F, joinedBaseForms, SecondEntryForms.cast_ψ_apply_cast]
      have hmem := Finset.mem_inter.2 ⟨subset_siteNbhd _ 2 (Finset.mem_singleton_self x), hx'⟩
      exact segmentMixReal P.lie (s := P.θ x) (fun hs ↦ hψi x (P.nearI x hx' hs hmem))
        (fun hs ↦ hψo x (P.nearO x hx' hs hmem))
    refine ⟨hWr,hA',hK',hψ',?_,hA'⟩
    intro μ x hx
    have hsc {Z : Matrix (Fin N) (Fin N) ℂ} (hz : Z ∈ G.lie) :
        (aC D.toSeqDom)⁻¹ • Z ∈ G.lie := by
      rw [← Complex.ofReal_inv]
      exact G.smul_mem_lie hz _
    have hd : Ds2 (aC D.toSeqDom) U (F t).K μ x ∈ G.lie := by
      unfold Ds2
      refine P.lie.sum_mem _ fun ν _ ↦ ?_
      split_ifs with hn
      · exact hsc (P.lie.sub_mem (G.Ad_mem_lie (WalkFamilies.val_mem_G G hU ⟨x, ν, false⟩)
          (hK' ν μ _ hn (plaqIn_swap (hx.2 ν hn).2))) (hK' ν μ _ hn (plaqIn_swap (hx.2 ν hn).1)))
      · exact G.zero_mem_lie
    have h₁ : D0 (aC D.toSeqDom) U (F t).ψ μ x ∈ G.lie :=
      hsc (P.lie.sub_mem (G.Ad_mem_lie (hU μ x) (hψ' _ hx.1.2)) (hψ' _ hx.1.1))
    exact P.lie.sub_mem (P.lie.sub_mem
      (current_mem_lie_of_isGField P.lie (a := aC D.toSeqDom) rfl hWr μ x) hd) h₁
  · intro z μ x
    change _ = _ + _ + (current (aC D.toSeqDom) P.lie (W z) μ x -
      Ds2 (aC D.toSeqDom) U (F z).K μ x - D0 (aC D.toSeqDom) U (F z).ψ μ x)
    abel

end CoreLean.WilsonLoop.ZoneSetup
