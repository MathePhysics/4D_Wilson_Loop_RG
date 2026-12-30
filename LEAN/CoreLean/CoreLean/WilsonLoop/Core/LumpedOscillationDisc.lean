module

public import CoreLean.WilsonLoop.Core.AssignedTermKept
public import CoreLean.WilsonLoop.Core.BoundaryMoveHolo
public import CoreLean.WilsonLoop.Core.PairCurrentAnalytic
public import CoreLean.WilsonLoop.Core.MovedPairForms

/-!
# The change of one term along a complex move

Core (`BALABAN_CORE.tex`), `lem:lumped-oscillation`, part (5). The current is formed after moving the
configuration. The boundary field is transported and the rotation includes
the exponential of the logarithm of the inverse gauge transformation.
-/

@[expose] public section

open Finset Filter
open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Metric Lattices SeqDom SequenceAverages SequenceIndex MultiscaleAverages LatticePaths
  RelativeAverage RegularAverages AxialStraightLattice RetainedGauge RetainedUnit AverageHolo
  PairConcrete RetainedAdmissiblePair WalkLocal RetainedSmallField

namespace LumpedOscillation

/-- The family on a one-dimensional polydisc associated to a complex line. -/
def linePolydisc {P : Type*} (q : ℂ → P) (Z : ℝ) : PolydiscFamily P :=
  ⟨1, 0, fun _ ↦ Z, fun s ↦ q (s 0)⟩

/-- Schwarz's lemma on a disc, applied to the difference from the central value. -/
theorem norm_change_on_disc {v : ℂ → ℂ} {Z b : ℝ} (hZ : 1 < Z)
    (ha : AnalyticOnNhd ℂ v (ball 0 Z))
    (hb : ∀ z ∈ ball (0 : ℂ) Z, ‖v z - v 0‖ ≤ b) :
    ‖v 1 - v 0‖ ≤ b / Z := by
  have h1 : (1 : ℂ) ∈ ball 0 Z := by simpa [mem_ball_zero_iff]
  simpa using Complex.norm_sub_le_div_mul_norm_sub_of_mapsTo_ball_of_mem_closedBall
    ha.differentiableOn hb (ball_subset_closedBall h1) (hb _ h1)

variable {N m j : ℕ} [NeZero m] {G : GaugeGroup N} {π : CubeGrid m}
  {Q : Type*} {T : BoundaryFamily N π j Q} {X : Finset π.Idx}
  {𝒟 : Set (Finset π.Idx)} {𝔘 : (Y : Finset π.Idx) → Set (PairOn N (T.support Y))}
  {Ω : ℕ → Finset (Site m)} {ρ : BoundaryRadii} {geo : BoundaryGeometry π}
  {Sg : ℕ → Set (Fin 4 × Site m)} {adm : Finset π.Idx → Set (Site m → (Matrix (Fin N) (Fin N) ℂ)ˣ)}
  {F : ScaleForms N m} {p : Q} {q : ℂ → BdArgs N m j (T.support X)} {Z : ℝ}

/-- The value of a boundary or relic term at the arguments of a disc. -/
def discValue (T : BoundaryFamily N π j Q) (X : Finset π.Idx) (F : ScaleForms N m)
    (p : Q) (q : ℂ → BdArgs N m j (T.support X)) (z : ℂ) : ℂ :=
  T X (q z).1 F p (q z).2.1 (q z).2.2

/-- Joint analyticity of a reading, using the domain to get complexified
boundary fields on the bonds which the term reads. -/
theorem analyticOnNhd_boundary_read (h : T.IsBoundaryShape G 𝒟 𝔘 Ω ρ geo Sg adm)
    (hX : X ∈ 𝒟) (ha : AnalyticOnNhd ℂ (T.tripleEmbedding X ∘ q) (ball 0 Z))
    (hd : Set.MapsTo q (ball 0 Z) (T.domain X F p))
    (hc : ∀ z ∈ ball (0 : ℂ) Z, (q z).1.MemComplexified G ∧
      ∀ x, (q z).2.1 x ∈ G.complexified) :
    AnalyticOnNhd ℂ (discValue T X F p q) (ball 0 Z) := by
  intro z hz
  have he := isOpen_ball.eventually_mem hz
  refine (h.holomorphicAlong X hX F p).analyticAt_comp (ψ := q)
    (he.mono fun w hw ↦ (ha w hw).differentiableAt) ?_
  exact he.mono fun w hw ↦ ⟨hd hw, (hc w hw).1, (hc w hw).2,
    fun i μ x hx ↦ ((h.domain_admissible X hX F p _ (hd hw)).2 i μ x hx).1⟩

/-- The change of a boundary term retains the exponential in its linear size. -/
theorem norm_boundary_disc {B κ : ℝ} (h : T.IsBounded G 𝒟 𝔘 Ω ρ geo Sg adm B κ)
    (hX : X ∈ 𝒟) (hZ : 1 < Z) (ha : AnalyticOnNhd ℂ (T.tripleEmbedding X ∘ q) (ball 0 Z))
    (hd : Set.MapsTo q (ball 0 Z) (T.domain X F p))
    (hc : ∀ z ∈ ball (0 : ℂ) Z, (q z).1.MemComplexified G ∧
      ∀ x, (q z).2.1 x ∈ G.complexified) :
    ‖discValue T X F p q 1 - discValue T X F p q 0‖ ≤
      2 * (B * Real.exp (-κ * π.linSize X)) / Z := by
  refine norm_change_on_disc hZ (analyticOnNhd_boundary_read h.toIsBoundaryShape hX ha hd hc) ?_
  intro z hz
  rw [two_mul]
  exact (norm_sub_le ..).trans (add_le_add (h.norm_le X hX F p _ (hd hz))
    (h.norm_le X hX F p _ (hd (mem_ball_self (one_pos.trans hZ)))))

/-- For a relic one needs only the oscillation along the family, uniformly in
the pending variables. -/
theorem norm_relic_disc {𝒜 : Set (PolydiscFamily (BdArgs N m j (T.support X)))} {b : ℝ}
    (h : T.IsBoundaryShape G 𝒟 𝔘 Ω ρ geo Sg adm) (hX : X ∈ 𝒟)
    (hv : T.VariesBy X 𝒜 b) (hZ : 1 < Z) (hm : linePolydisc q Z ∈ 𝒜)
    (ha : AnalyticOnNhd ℂ (T.tripleEmbedding X ∘ q) (ball 0 Z))
    (hd : Set.MapsTo q (ball 0 Z) (T.domain X F p))
    (hc : ∀ z ∈ ball (0 : ℂ) Z, (q z).1.MemComplexified G ∧
      ∀ x, (q z).2.1 x ∈ G.complexified) :
    ‖discValue T X F p q 1 - discValue T X F p q 0‖ ≤ b / Z := by
  refine norm_change_on_disc hZ (analyticOnNhd_boundary_read h hX ha hd hc) ?_
  have he : Set.MapsTo (fun s : Fin 1 → ℂ ↦ s 0) (linePolydisc q Z).domain (ball 0 Z) :=
    fun _ hs ↦ mem_polydisc.1 hs (0 : Fin 1)
  have hh : (linePolydisc q Z).IsHolomorphic (T.tripleEmbedding X) :=
    ha.differentiableOn.comp (differentiable_apply (0 : Fin 1)).differentiableOn he
  intro z hz
  exact hv F p _ hm hh (hd.comp he) (fun _ ↦ z) (mem_polydisc.2 fun _ ↦ hz)
    0 (mem_polydisc.2 fun _ ↦ mem_ball_self (one_pos.trans hZ))

section Transport

variable {S : SeqDom} {Y : Finset (Site (SequenceAverages.N0 S))}
  {hG : G.LieInput} {U : Config N (SequenceAverages.N0 S)}
  {H : Form1 N (SequenceAverages.N0 S)}
  {W : Set (Fin 4 × Site (SequenceAverages.N0 S))}
  {Sb : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 S))}
  {r : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {B : Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ}
  {h : Fin j → Form1 N (SequenceAverages.N0 S)}

variable (S hG U H W Y Sb r B h) in
/-- The pair of the moved real field with its own current, the rotation
`r exp(izB)` and the transported boundary field. Here `iB = -log w`. -/
def transportedDisc (z : ℂ) : BdArgs N (SequenceAverages.N0 S) j Y :=
  (PairOn.ofCurrent (aC S) hG Y (expMul (aC S) (moveForm hG S W (z • H)) U),
    fun x ↦ r x * expU (Complex.I • (z • B x)), moveField S U 0 (moveForm hG S W (z • H)) Sb h)

/-- Holomorphy of all three arguments of the term. This includes the change
of the current and the logarithm in `lem:boundary-transport`(i). -/
theorem analyticAt_transportedDisc {h₀ : ℕ} {c C α : ℝ} (K : MoveConst G h₀ c C)
    (hS : MoveSeq h₀ S) {𝔅 : Set (BPt S)}
    (hb : ∀ (i : Fin j) μ x, (μ, x) ∈ Sb (i + 1) →
      (∃ p₁ p₂ : BPt S, MoveBlocks S U α 𝔅 i p₁ p₂ μ (crd S i (S.ef x))) ∧
        h i μ x ∈ G.lieC ∧ ‖h i μ x‖ ≤ 1 / 16)
    {z : ℂ} (hs : SmallMove G S c U 0 (moveForm hG S W (z • H)) α 𝔅) :
    AnalyticAt ℂ (BdArgs.embed ∘ transportedDisc S Y hG U H W Sb r B h) z := by
  have hl : AnalyticAt ℂ (fun w : ℂ ↦ w • H) z := analyticAt_id.smul analyticAt_const
  have hm : AnalyticAt ℂ (fun w : ℂ ↦ moveForm hG S W (w • H)) z :=
    ((moveForm hG S W).analyticAt _).comp hl
  change AnalyticAt ℂ (fun w : ℂ ↦ ((PairOn.ofCurrent (aC S) hG Y
    (expMul (aC S) (moveForm hG S W (w • H)) U)).toAmbient,
    (fun x ↦ (r x * expU (Complex.I • (w • B x)) : (Matrix (Fin N) (Fin N) ℂ)ˣ).val),
    moveField S U 0 (moveForm hG S W (w • H)) Sb h)) z
  refine AnalyticAt.prod (PairOn.analyticAt_toAmbient_ofCurrent (aC S) hG Y ?_)
    (AnalyticAt.prod (AnalyticAt.pi fun x ↦ ?_) (AnalyticAt.pi fun i ↦ AnalyticAt.pi fun μ ↦ AnalyticAt.pi fun x ↦ ?_))
  · intro μ x
    exact analyticAt_expMul (A := fun w : ℂ ↦ moveForm hG S W (w • H))
      (U := fun _ ↦ U) (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 hm μ) x) analyticAt_const
  · exact analyticAt_const.mul (analyticAt_expU (f := fun w : ℂ ↦ w • B x)
      (analyticAt_id.smul analyticAt_const) Complex.I)
  · unfold moveField
    by_cases hx : (μ, x) ∈ Sb (i + 1)
    · simp only [hx, ite_true]
      obtain ⟨⟨p₁, p₂, hbl⟩, h₁, h₂⟩ := hb i μ x hx
      have hf := (K.field S hS U 0 _ α 𝔅 hs i p₁ p₂ μ _ hbl c K.c_pos.le le_rfl
        (fun ν y hy hy' ↦ (hbl.scaled_le hy (hs.size ν y (hbl.subset hy) (hbl.subset hy')).2).1)
        _ h₁ h₂).2.2
      exact hf.comp_of_eq (g := fun p : Form1 N (SequenceAverages.N0 S) ×
        Form1 N (SequenceAverages.N0 S) × Matrix (Fin N) (Fin N) ℂ ↦
        fieldTransport S U p.1 p.2.1 i μ (crd S i (S.ef x)) p.2.2)
        (f := fun w : ℂ ↦ (0, moveForm hG S W (w • H), h i μ x))
        (analyticAt_const.prod (hm.prod analyticAt_const)) rfl
    · simp only [hx, ite_false]
      exact analyticAt_const

/-- Complexified values for the current and rotation along the move. -/
theorem transportedDisc_complexified (hU : ∀ μ x, U μ x ∈ G.complexified)
    (hr : ∀ x, r x ∈ G.complexified) (hB : ∀ x, B x ∈ G.lieC) (z : ℂ) :
    (transportedDisc S Y hG U H W Sb r B h z).1.MemComplexified G ∧
      ∀ x, (transportedDisc S Y hG U H W Sb r B h z).2.1 x ∈ G.complexified :=
  ⟨PairOn.memComplexified_ofCurrent _ hG (expMul_mem_complexified hG hU
    (moveForm_mem hG S W (z • H))), fun x ↦ G.complexified.mul_mem (hr x)
      (expU_mem_complexified hG ((G.lieCSubmodule hG).smul_mem _ (hB x)))⟩

end Transport

/-- An uncollected term on the move with its own current. Holomorphy and
the bound come from the family of `𝐑`-terms in `def:other-terms`(i). -/
theorem norm_rTerm_disc {R : RTermFamily N π}
    {P : (Y : Finset π.Idx) → Set (PairOn N (R.sites Y))}
    {g : CubeGrid m} {ϱ κ : ℝ} (hR : R.IsBounded G P g ϱ κ)
    (hX : X ∈ Cubes.domains π.num) (hZ : 1 < Z)
    (hG : G.LieInput) (a : ℂ) {U : Config N m} (hU : ∀ μ x, U μ x ∈ G.complexified)
    {H : Form1 N m} (hH : ∀ μ x, H μ x ∈ G.lieC) :
    let q := fun z : ℂ ↦ PairOn.ofCurrent a hG (R.sites X) (expMul a (z • H) U)
    Set.MapsTo q (ball 0 Z) (R.domain X) →
    ‖R X (q 1) - R X (q 0)‖ ≤ 2 * (ϱ * Real.exp (-κ * π.linSize X)) / Z := by
  intro q hd
  have ha : AnalyticOnNhd ℂ (R X ∘ q) (ball 0 Z) := by
    intro z hz
    refine HolomorphicAlongFamilies.analyticAt_comp (hR.holomorphicAlong X hX)
      (ψ := q) (Eventually.of_forall fun w ↦ ?_) ?_
    · refine (PairOn.analyticAt_toAmbient_ofCurrent a hG (R.sites X)
        (U := fun w : ℂ ↦ expMul a (w • H) U) (p₀ := w) ?_).differentiableAt
      intro μ x
      exact analyticAt_expMul (A := fun w : ℂ ↦ w • H) (U := fun _ ↦ U)
        (analyticAt_id.smul analyticAt_const) analyticAt_const
    · refine (isOpen_ball.eventually_mem hz).mono fun w hw ↦ ⟨hd hw, ?_⟩
      exact PairOn.memComplexified_ofCurrent a hG (expMul_mem_complexified hG hU
        (A := w • H) (fun μ x ↦ (G.lieCSubmodule hG).smul_mem _ (hH μ x)))
  refine norm_change_on_disc hZ ha ?_
  intro z hz
  rw [two_mul]
  exact (norm_sub_le ..).trans (add_le_add (hR.norm_le X hX _ (hd hz))
    (hR.norm_le X hX _ (hd (mem_ball_self (one_pos.trans hZ)))))

end LumpedOscillation

end CoreLean.WilsonLoop

end
