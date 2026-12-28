module

public import CoreLean.WilsonLoop.Core.BoundaryMoveHolo
public import CoreLean.WilsonLoop.Core.ArgBoundary
public import CoreLean.WilsonLoop.Core.BoundaryMembership

@[expose] public section

/-!
# The functions of the old boundary and relic terms at the arguments of a step

Core, `prop:boundary-potentials-pairs`: the functions `Φ_𝐁(x; 𝐇)` of the boundary terms and the relic terms of the earlier scales, at the arguments `x` of a new
boundary term. The data of the move is that of the representative: the gauge field `U` and the form `A'`, the difference of the second entry of the pair and the current
of `e^{iaA'}U`, the rotation, and the boundary fields of the earlier scales.

* `RepArgs.moveBase`: the data of the move; `RepArgs.analyticAt_moveBase_D`: its difference form is holomorphic in the parameters.
* `RepArgs.Rel.moveRel`: representatives of related pairs give related data.
* `RepArgs.RealPair.form_mem`: the form `A'` of a real pair lies in `𝔤` where it is small.
* `OldTerm`, `OldTerm.fn`: a term of an earlier scale and its function, for a relic term less the value at `𝐇 = 0`.
* `OldTerm.IsRead`, `OldTerm.fn_analyticAt`, `OldTerm.fn_rel`, `OldTerm.formReads`: the hypotheses on the functions in `isArgPotential_boundaryPot`.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField SequenceOperators RetainedAdmissiblePair

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {j : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {hG : G.LieInput} {S : SeqDom}

namespace RepArgs

/-- **The data of a move over a representative**, for a term of the scale `j' ≤ j`. -/
def moveBase (hG : G.LieInput) {j' : ℕ} (hj' : j' ≤ j) (x : RepArgs N (SequenceAverages.N0 S) j) : MoveBase N (SequenceAverages.N0 S) j' where
  U := x.U
  A := x.A
  D := x.current (PairConcrete.aC S) - CoreLean.current (PairConcrete.aC S) hG (x.config (PairConcrete.aC S))
  r := x.r
  h i := x.h (Fin.castLE hj' i)

theorem moveBase_D_mem {j' : ℕ} (hj' : j' ≤ j) (hle : G.carrier ≤ G.complexified) {x : RepArgs N (SequenceAverages.N0 S) j} (hb : x.IsBase G) (hl : x.LieForms G)
    (μ : Fin 4) (y : Site (SequenceAverages.N0 S)) : (x.moveBase hG hj').D μ y ∈ G.lieC :=
  (G.lieCSubmodule hG).sub_mem ((G.lieCSubmodule hG).add_mem ((G.lieCSubmodule hG).add_mem
    (CoreLean.WalkFamilies.Ds2_mem_lieC hG _ (fun μ z => hle (hb.U_mem μ z)) hb.K_mem μ y) (WilsonLoop.D0_mem_lieC hG _ (fun μ z => hle (hb.U_mem μ z)) hb.ψ_mem μ y))
      (hl.2 μ y)) (current_mem_lieC _ hG (config_mem (T := S) hG hle hb hl) μ y)

omit [NeZero N] in
theorem analyticAt_moveBase_A {x₀ : RepArgs N (SequenceAverages.N0 S) j} (z₀ : RepCoords hG (SequenceAverages.N0 S) j) :
    AnalyticAt ℂ (fun z : RepCoords hG (SequenceAverages.N0 S) j => (x₀.ofCoords z).A) z₀ := by
  have h0 : AnalyticAt ℂ (fun z : RepCoords hG (SequenceAverages.N0 S) j => z.1) z₀ := analyticAt_fst
  exact AnalyticAt.pi fun μ => AnalyticAt.pi fun y => ((G.lieCSubmodule hG).subtypeL.analyticAt _).comp (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 h0 μ) y)

theorem analyticAt_moveBase_D {j' : ℕ} (hj' : j' ≤ j) {x₀ : RepArgs N (SequenceAverages.N0 S) j} (z₀ : RepCoords hG (SequenceAverages.N0 S) j) :
    AnalyticAt ℂ (fun z : RepCoords hG (SequenceAverages.N0 S) j => ((x₀.ofCoords z).moveBase hG hj').D) z₀ := by
  have h0 : AnalyticAt ℂ (fun z : RepCoords hG (SequenceAverages.N0 S) j => z.2.1) z₀ := analyticAt_fst.comp analyticAt_snd
  have hp : AnalyticAt ℂ (fun z : RepCoords hG (SequenceAverages.N0 S) j => (x₀.ofCoords z).p) z₀ :=
    AnalyticAt.pi fun μ => AnalyticAt.pi fun y => ((G.lieCSubmodule hG).subtypeL.analyticAt _).comp (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 h0 μ) y)
  exact ((analyticAt_const (v := Ds2 (PairConcrete.aC S) x₀.U x₀.K + D0 (PairConcrete.aC S) x₀.U x₀.ψ)).add hp).sub
    (analyticAt_current (PairConcrete.aC S) hG fun μ y => analyticAt_config (T := S) z₀ μ y)

omit [NeZero N] in
theorem analyticAt_moveBase_h {j' : ℕ} (hj' : j' ≤ j) {x₀ : RepArgs N (SequenceAverages.N0 S) j} (z₀ : RepCoords hG (SequenceAverages.N0 S) j) (i : Fin j') :
    AnalyticAt ℂ (fun z : RepCoords hG (SequenceAverages.N0 S) j => ((x₀.ofCoords z).moveBase hG hj').h i) z₀ := by
  have h3 : AnalyticAt ℂ (fun z : RepCoords hG (SequenceAverages.N0 S) j => z.2.2.2) z₀ := analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd)
  exact AnalyticAt.pi fun μ => AnalyticAt.pi fun y => ((G.lieCSubmodule hG).subtypeL.analyticAt _).comp
    (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 (analyticAt_pi_iff.1 h3 (Fin.castLE hj' i)) μ) y)

section Relation

variable {𝔅 : Set (BPt S)} {Y₀ Y D : Finset (Site (SequenceAverages.N0 S))} {Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 S))}
  {Sb : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 S))} {u s : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {x x' : RepArgs N (SequenceAverages.N0 S) j}

omit [NeZero N] in
theorem mem_innerBondsIn_of_isInteriorBond {W : Finset (Site (SequenceAverages.N0 S))} {μ : Fin 4} {y : Site (SequenceAverages.N0 S)}
    (h : IsInteriorBond S (W : Set (Site (SequenceAverages.N0 S))) μ y) : (μ, y) ∈ innerBondsIn W :=
  mem_innerBondsIn.2 fun ν hν => ⟨plaqIn_coe_iff.1 (RetainedSmallField.plaqIn_swap (h.2 ν hν).1), plaqIn_coe_iff.1 (RetainedSmallField.plaqIn_swap (h.2 ν hν).2)⟩

/-- **Representatives of related pairs give related data**, if the blocks of `𝔅` and the support `Y₀` of the term lie in `D` and `Y`, and the bonds of its boundary
fields lie in the sets `Rb`. -/
theorem Rel.moveRel {j' : ℕ} (hj' : j' ≤ j) (h : x.Rel (PairConcrete.aC S) Y D Rb u s x') (hu : ∀ y, u y ∈ G.carrier) (h𝔅 : ∀ y ∈ blockSet S 𝔅, y ∈ D)
    (hYD : Y₀ ⊆ D) (hY : Y₀ ⊆ Y) (hSb : ∀ (i : Fin j') μ y, (μ, y) ∈ Sb (i + 1) → (μ, y) ∈ Rb (Fin.castLE hj' i)) :
    MoveRel S u s 𝔅 Y₀ Sb (x.moveBase hG hj') (x'.moveBase hG hj') where
  config μ y h1 h2 := h.U (μ, y) (mem_bondsIn.2 ⟨h𝔅 y h1, h𝔅 _ h2⟩)
  current μ y hy := by
    have h1 := h.J (μ, y) (innerBondsIn_mono hYD (mem_innerBondsIn_of_isInteriorBond hy))
    have h2 := current_congr_interior hG (U := x'.config (PairConcrete.aC S)) (U' := (x.config (PairConcrete.aC S)).gauge u)
      (fun ν z hz => h.U (ν, z) (mem_bondsIn.2 ⟨hYD hz.1, hYD hz.2⟩)) hy
    show x'.current (PairConcrete.aC S) μ y - CoreLean.current (PairConcrete.aC S) hG (x'.config (PairConcrete.aC S)) μ y =
      Ad (u y) (x.current (PairConcrete.aC S) μ y - CoreLean.current (PairConcrete.aC S) hG (x.config (PairConcrete.aC S)) μ y)
    rw [h2, current_gauge_of_mem_carrier _ hG _ hu, Ad_sub]
    exact congrArg (· - _) h1
  rotation y hy := h.r y (hY hy)
  field i μ y hy := h.h _ μ y (hSb i μ y hy)

/-- The form `A'` of a real pair has its values in `𝔤` at the bonds at which it is small. -/
theorem RealPair.form_mem {r : ℝ} (hr : G.IsLogRadius r) (h : x.RealPair G (PairConcrete.aC S) Y D Rb) (hU : ∀ μ y, x.U μ y ∈ G.carrier) {μ : Fin 4}
    {y : Site (SequenceAverages.N0 S)} (hb : (μ, y) ∈ bondsIn D) (hA : a0 S * ‖x.A μ y‖ ≤ 1 / 2) (hA' : 2 * (a0 S * ‖x.A μ y‖) ≤ r) : x.A μ y ∈ G.lie := by
  have ha := a0_pos S
  have hn : ‖Complex.I • (PairConcrete.aC S • x.A μ y)‖ = a0 S * ‖x.A μ y‖ := by
    rw [CoreLean.norm_I_smul, norm_smul, show ‖PairConcrete.aC S‖ = a0 S by rw [PairConcrete.aC, Complex.norm_real, Real.norm_of_nonneg ha.le]]
  have hW : expU (Complex.I • (PairConcrete.aC S • x.A μ y)) ∈ G.carrier := by
    have h1 := G.carrier.mul_mem (h.U _ hb) (G.carrier.inv_mem (hU μ y))
    rwa [show x.config (PairConcrete.aC S) μ y = expU (Complex.I • (PairConcrete.aC S • x.A μ y)) * x.U μ y from rfl, mul_inv_cancel_right] at h1
  have h1 : ‖((expU (Complex.I • (PairConcrete.aC S • x.A μ y)) : GLN) : Mat) - 1‖ ≤ r := by
    rw [expU_val]
    have h2 := norm_exp_sub_one_sub_le (Complex.I • (PairConcrete.aC S • x.A μ y)) (by rw [hn]; linarith only [hA])
    have h3 := norm_le_norm_sub_add (NormedSpace.exp (Complex.I • (PairConcrete.aC S • x.A μ y)) - 1) (Complex.I • (PairConcrete.aC S • x.A μ y))
    rw [hn] at h2 h3
    have h4 := mul_le_mul_of_nonneg_left (hA.trans (by norm_num : (1 / 2 : ℝ) ≤ 1)) (mul_nonneg ha.le (norm_nonneg (x.A μ y)))
    linarith only [h2, h3, h4, hA']
  obtain ⟨B, hB, -, -, h2, -⟩ := hr.chart _ hW h1
  have h3 : LogM (NormedSpace.exp (Complex.I • (PairConcrete.aC S • x.A μ y))) = Complex.I • (PairConcrete.aC S • x.A μ y) :=
    LogM_exp (by rw [hn]; linarith only [hA, Real.log_two_gt_d9])
  rw [expU_val, h3] at h2
  have h4 : PairConcrete.aC S • x.A μ y = B := smul_right_injective _ Complex.I_ne_zero h2
  have h5 : x.A μ y = (((a0 S)⁻¹ : ℝ) : ℂ) • B := by
    rw [← h4, smul_smul, PairConcrete.aC, ← Complex.ofReal_mul, inv_mul_cancel₀ ha.ne', Complex.ofReal_one, one_smul]
  rw [h5]
  exact G.smul_mem_lie hB _

end Relation

end RepArgs

/-! ### The terms of the earlier scales -/

variable {P : Type*} {n : ℕ}

/-- **A boundary term or a relic term of an earlier scale**: its family and its domain, the sets of bonds of the boundary fields, the blocks on which its move is
regular, the anchors of the relic regions on whose pending variables it may depend, and the set of its rotations. -/
structure OldTerm (N : ℕ) [NeZero N] (S : SeqDom) (n : ℕ) (P : Type*) where
  j : ℕ
  π : CubeGrid (SequenceAverages.N0 (oldSeq S n))
  B : BoundaryFamily N π j P
  X : Finset π.Idx
  geo : BoundaryGeometry π
  Sd : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 (oldSeq S n)))
  𝔅 : Set (BPt (oldSeq S n))
  An : Finset (Site (SequenceAverages.N0 (oldSeq S n)))
  ad : Set (Site (SequenceAverages.N0 (oldSeq S n)) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
  relic : Prop

namespace OldTerm

variable (hG) in
/-- **The function of a term at the arguments `x`**, for a relic term less its value at the form `0`. The form is read at the bonds of the set `Xd`. -/
def fn (o : OldTerm N S n P) (hj : o.j ≤ j) (fl : ScaleForms N (SequenceAverages.N0 S)) (p : P) (Xd : Set (Tor (ellT S.L S.mT)))
    (x : RepArgs N (SequenceAverages.N0 S) j) (H : Form1 N (SequenceAverages.N0 S)) : ℂ :=
  (x.moveBase hG hj).fn hG o.B o.geo o.Sd o.X fl p (bondsSet S Xd) H - if o.relic then (x.moveBase hG hj).fn hG o.B o.geo o.Sd o.X fl p (bondsSet S Xd) 0 else 0

/-- **The properties of the family of a term** which a step uses: those of `def:other-terms`(ii), (iii), and its locality. -/
structure IsShaped (G : GaugeGroup N) (o : OldTerm N S n P) : Prop where
  shape : ∃ (𝒟 : Set (Finset o.π.Idx)) (𝔘 : (X : Finset o.π.Idx) → Set (PairOn N (o.B.support X))) (Ω : ℕ → Finset (Site (SequenceAverages.N0 (oldSeq S n))))
    (ρ : BoundaryRadii) (adm : Finset o.π.Idx → Set (Site (SequenceAverages.N0 (oldSeq S n)) → (Matrix (Fin N) (Fin N) ℂ)ˣ))
    (anchors : Finset o.π.Idx → Finset (Site (SequenceAverages.N0 (oldSeq S n)))), o.B.IsBoundaryShape G 𝒟 𝔘 Ω ρ o.geo o.Sd adm ∧ o.X ∈ 𝒟 ∧
      o.B.ReadsRotatedFields G 𝒟 anchors ∧ anchors o.X = o.An ∧ adm o.X = o.ad
  interior : o.B.InteriorLocal o.X
  anchors_subset : o.An ⊆ o.B.support o.X

/-- The sets of a term lie in those of the arguments: the blocks and the support in `D`, the support in `Y`, the bonds of its boundary fields in `Rb`, and its anchors
in `An`. -/
structure IsInside (o : OldTerm N S n P) (hj : o.j ≤ j) (Y D : Finset (Site (SequenceAverages.N0 S))) (Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 S)))
    (An : Finset (Site (SequenceAverages.N0 S))) : Prop where
  blocks : ∀ y ∈ blockSet (oldSeq S n) o.𝔅, y ∈ D
  support : o.B.support o.X ⊆ Y
  bonds : ∀ (i : Fin o.j) μ y, (μ, y) ∈ o.geo.boundaryBondsIn o.Sd (o.B.support o.X) (i + 1) → (μ, y) ∈ Rb (Fin.castLE hj i)
  anchors : o.An ⊆ An

variable (hG) in
/-- **What the term uses at the arguments `x`**, at the forms with numbers less than `t_*` over the gauge field `U` of `x` (`MoveBase.IsRead`). -/
def IsRead (o : OldTerm N S n P) (hj : o.j ≤ j) (c α : ℝ) (fl : ScaleForms N (SequenceAverages.N0 S)) (p : P) (Xd Zs : Set (Tor (ellT S.L S.mT))) (β ts E : ℝ)
    (x : RepArgs N (SequenceAverages.N0 S) j) : Prop :=
  (x.moveBase hG hj).IsRead hG c α o.𝔅 o.B o.geo o.Sd o.X fl p (bondsSet S Xd) o.An o.ad Xd Zs x.U β ts E

variable {o : OldTerm N S n P} {hj : o.j ≤ j} {h₀ : ℕ} {c C α : ℝ} {fl : ScaleForms N (SequenceAverages.N0 S)} {p : P} {Xd Zs : Set (Tor (ellT S.L S.mT))} {β ts E : ℝ}

/-- The function reads the form at the sites of its set. -/
theorem formReads (x : RepArgs N (SequenceAverages.N0 S) j) : FormReads Xd (o.fn hG hj fl p Xd x) := fun _ _ hH =>
  congrArg (· - _) (boundaryMoveFn_reads (S := oldSeq S n) hG fun b hb => hH b.1 b.2 hb.1)

/-- The form `0` has the numbers of every form. -/
theorem fieldBounds_zero {X : Set (Tor (ellT S.L S.mT))} {V : Config N (SequenceAverages.N0 S)} {β t : ℝ} {H : Form1 N (SequenceAverages.N0 S)}
    (h : FieldBounds S X n V β t H) : FieldBounds S X n V β t (0 : Form1 N (SequenceAverages.N0 S)) := by
  have h0 : ‖(0 : ℂ)‖ ≤ 1 := by rw [norm_zero]; exact zero_le_one
  have h1 := h.smul h0
  rwa [zero_smul, one_mul] at h1

/-- **The functions are holomorphic in the parameters and the form.** -/
theorem fn_analyticAt (K : MoveConst G h₀ c C) (hSq : MoveSeq h₀ (oldSeq S n)) (hle : G.carrier ≤ G.complexified) (ho : o.IsShaped G) (hE : 0 < E)
    {x₀ : RepArgs N (SequenceAverages.N0 S) j} {W : Set (RepCoords hG (SequenceAverages.N0 S) j)} (hW : IsOpen W)
    (hx : ∀ z ∈ W, o.IsRead hG hj c α fl p Xd Zs β ts E (x₀.ofCoords z)) {z₀ : RepCoords hG (SequenceAverages.N0 S) j} (hz₀ : z₀ ∈ W)
    {H : Form1 N (SequenceAverages.N0 S)} (hH : ∀ ν y, H ν y ∈ G.lieC) {h : ℝ} (hh : h < ts) (h1 : FieldBounds S Xd n x₀.U β h H)
    (h2 : FieldBounds S Zs n x₀.U β (h * E) H) :
    AnalyticAt ℂ (fun q : RepCoords hG (SequenceAverages.N0 S) j × Form1 N (SequenceAverages.N0 S) => o.fn hG hj fl p Xd (x₀.ofCoords q.1) q.2) (z₀, H) := by
  obtain ⟨𝒟, 𝔘, Ω, ρ, adm, anchors, hB, hX, -⟩ := ho.shape
  have key : ∀ H : Form1 N (SequenceAverages.N0 S), (∀ ν y, H ν y ∈ G.lieC) → FieldBounds S Xd n x₀.U β h H → FieldBounds S Zs n x₀.U β (h * E) H →
      AnalyticAt ℂ (fun q : RepCoords hG (SequenceAverages.N0 S) j × Form1 N (SequenceAverages.N0 S) =>
        ((x₀.ofCoords q.1).moveBase hG hj).fn hG o.B o.geo o.Sd o.X fl p (bondsSet S Xd) q.2) (z₀, H) := fun H hH h1 h2 =>
    MoveBase.fn_analyticAt (S := S) (U₀ := x₀.U) (A := fun z => (x₀.ofCoords z).A) (D := fun z => ((x₀.ofCoords z).moveBase hG hj).D) (r := fun z => (x₀.ofCoords z).r)
      (h := fun z => ((x₀.ofCoords z).moveBase hG hj).h) K hSq hG hle hB hX hE hW (fun z _ => RepArgs.analyticAt_moveBase_A z)
      (fun z _ => RepArgs.analyticAt_moveBase_D hj z) (fun z _ y => (RepArgs.analyticAt_r z y).1) (fun z _ i => RepArgs.analyticAt_moveBase_h hj z i) hx hz₀ hH hh h1 h2
  refine (key H hH h1 h2).fun_sub ?_
  by_cases hr : o.relic
  · simp only [hr, ite_true]
    exact (key 0 (fun _ _ => (G.lieCSubmodule hG).zero_mem) (fieldBounds_zero h1) (fieldBounds_zero h2)).comp_of_eq
      (f := fun q : RepCoords hG (SequenceAverages.N0 S) j × Form1 N (SequenceAverages.N0 S) => (q.1, (0 : Form1 N (SequenceAverages.N0 S))))
      (analyticAt_fst.prod analyticAt_const) rfl
  · simp only [hr, ite_false]
    exact analyticAt_const

/-- **The functions over representatives of related pairs correspond.** -/
theorem fn_rel (K : MoveConst G h₀ c C) (hSq : MoveSeq h₀ (oldSeq S n)) (hle : G.carrier ≤ G.complexified) {r : ℝ} (hr : G.IsLogRadius r) (hc : c ≤ 1 / 2) (hcr : 2 * c ≤ r)
    (ho : o.IsShaped G) (hE : 0 < E) {Y D : Finset (Site (SequenceAverages.N0 S))} {Rb : Fin j → Set (Fin 4 × Site (SequenceAverages.N0 S))}
    {An : Finset (Site (SequenceAverages.N0 S))} (hin : o.IsInside hj Y D Rb An) {x x' : RepArgs N (SequenceAverages.N0 S) j} (hb : x.IsBase G) (hb' : x'.IsBase G)
    (hx : o.IsRead hG hj c α fl p Xd Zs β ts E x) (hx' : o.IsRead hG hj c α fl p Xd Zs β ts E x')
    {u s : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hu : ∀ y, u y ∈ G.carrier) (hs : ∀ y, s y ∈ G.carrier)
    (hreal : u = 1 ∨ x.RealPair G (PairConcrete.aC S) Y D Rb ∧ ∀ i μ y, fl i μ y ∈ G.lie)
    (hfl : ∀ i, 1 ≤ i → i ≤ j → ∀ μ, ∀ y ∈ Y, Ad (s y) (fl i μ y) = fl i μ y) (hsA : ∀ y ∈ An, s y = 1) (hrel : x.Rel (PairConcrete.aC S) Y D Rb u s x')
    {H : Form1 N (SequenceAverages.N0 S)} (hH : ∀ ν y, H ν y ∈ G.lieC) {h : ℝ} (hh : h < ts) (h1 : FieldBounds S Xd n x.U β h H)
    (h2 : FieldBounds S Zs n x.U β (h * E) H) (h1' : FieldBounds S Xd n x'.U β h (AdF1 u H)) (h2' : FieldBounds S Zs n x'.U β (h * E) (AdF1 u H)) :
    o.fn hG hj fl p Xd x' (AdF1 u H) = o.fn hG hj fl p Xd x H := by
  obtain ⟨𝒟, 𝔘, Ω, ρ, adm, anchors, hB, hX, hrot, e1, e2⟩ := ho.shape
  have hx1 := hx
  have hx1' := hx'
  unfold IsRead at hx1 hx1'
  rw [← e1, ← e2] at hx1 hx1'
  have hYD : o.B.support o.X ⊆ D := fun y hy => hin.blocks y (hx.support y hy)
  have hR := RepArgs.Rel.moveRel (S := oldSeq S n) (hG := hG) hj hrel hu hin.blocks hYD hin.support hin.bonds
  have hre : u = 1 ∨ ((∀ μ y, y ∈ blockSet (oldSeq S n) o.𝔅 → y + unit _ μ ∈ blockSet (oldSeq S n) o.𝔅 → (x.moveBase hG hj).A μ y ∈ G.lie) ∧
      (∀ μ y, IsInteriorBond (oldSeq S n) (o.B.support o.X : Set (Site (SequenceAverages.N0 (oldSeq S n)))) μ y → (x.moveBase hG hj).D μ y ∈ G.lie) ∧
      (∀ y ∈ o.B.support o.X, (x.moveBase hG hj).r y ∈ G.carrier) ∧
      (∀ (i : Fin o.j) μ y, (μ, y) ∈ o.geo.boundaryBondsIn o.Sd (o.B.support o.X) (i + 1) → (x.moveBase hG hj).h i μ y ∈ G.lie) ∧ ∀ i μ y, fl i μ y ∈ G.lie) := by
    refine hreal.imp_right fun ⟨k, k'⟩ => ⟨fun μ y hy hy' => ?_, fun μ y hy => ?_, fun y hy => k.r y (hin.support hy), fun i μ y hy => k.h _ μ y (hin.bonds i μ y hy), k'⟩
    · have h3 := ((hx.dom H hH h hh h1 h2).1.size μ y hy hy').1
      have h4 : a0 S * ‖x.A μ y‖ ≤ c := by
        refine (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans h3
        exact le_mul_of_one_le_right (a0_pos S).le (one_le_pow₀ (by exact_mod_cast S.Lpos))
      exact k.form_mem hr hb.U_mem (mem_bondsIn.2 ⟨hin.blocks y hy, hin.blocks _ hy'⟩) (h4.trans hc) (by linarith only [h4, hcr])
    · have h3 : CoreLean.current (PairConcrete.aC S) hG (x.config (PairConcrete.aC S)) μ y ∈ G.lie := by
        have h4 : CoreLean.current (PairConcrete.aC S) hG (x.config (PairConcrete.aC S)) μ y = CoreLean.current (PairConcrete.aC S) hG
            (fun ν z => if z ∈ o.B.support o.X ∧ z + unit _ ν ∈ o.B.support o.X then x.config (PairConcrete.aC S) ν z else 1) μ y :=
          current_congr_interior (S := oldSeq S n) hG (fun ν z hz => (ite_eq_left ⟨hz.1, hz.2⟩).symm) hy
        rw [h4]
        refine current_mem_lie hG (a0 S) (fun ν z => ?_) _ _
        split_ifs with hz
        exacts [k.U (ν, z) (mem_bondsIn.2 ⟨hYD hz.1, hYD hz.2⟩), G.carrier.one_mem]
      show x.current (PairConcrete.aC S) μ y - CoreLean.current (PairConcrete.aC S) hG (x.config (PairConcrete.aC S)) μ y ∈ G.lie
      have h4 := k.J (μ, y) (innerBondsIn_mono hYD (RepArgs.mem_innerBondsIn_of_isInteriorBond hy))
      rw [sub_eq_add_neg, ← neg_one_smul ℝ]
      refine hG.add_mem _ h4 _ ?_
      have h5 := G.smul_mem_lie h3 (-1)
      rwa [Complex.ofReal_neg, Complex.ofReal_one, ← Complex.ofReal_one, ← Complex.ofReal_neg, Complex.coe_smul] at h5
  have key : ∀ H : Form1 N (SequenceAverages.N0 S), (∀ ν y, H ν y ∈ G.lieC) → FieldBounds S Xd n x.U β h H → FieldBounds S Zs n x.U β (h * E) H →
      FieldBounds S Xd n x'.U β h (AdF1 u H) → FieldBounds S Zs n x'.U β (h * E) (AdF1 u H) →
        (x'.moveBase hG hj).fn hG o.B o.geo o.Sd o.X fl p (bondsSet S Xd) (AdF1 u H) = (x.moveBase hG hj).fn hG o.B o.geo o.Sd o.X fl p (bondsSet S Xd) H :=
    fun H hH h1 h2 h1' h2' => MoveBase.fn_eq_of_rel K hSq hG hle hB hX ho.interior hrot (e1 ▸ ho.anchors_subset) hb.U_mem hb'.U_mem hE hx1 hx1' hu hs hR
      (fun i hi hi' μ y hy => hfl i hi (hi'.trans hj) μ y (hin.support hy)) (fun y hy => hsA y (hin.anchors (e1 ▸ hy))) hre hH hh h1 h2 h1' h2'
  refine congrArg₂ (· - ·) (key H hH h1 h2 h1' h2') ?_
  by_cases hrl : o.relic
  · have e0 : AdF1 u (0 : Form1 N (SequenceAverages.N0 S)) = 0 := funext fun μ => funext fun y => map_zero (AdL (u y))
    have h3 := key 0 (fun _ _ => (G.lieCSubmodule hG).zero_mem) (fieldBounds_zero h1) (fieldBounds_zero h2) (e0.symm ▸ fieldBounds_zero h1')
      (e0.symm ▸ fieldBounds_zero h2')
    exact (ite_eq_left hrl).trans (((congrArg _ e0.symm).trans h3).trans (ite_eq_left hrl).symm)
  · exact (ite_eq_right hrl).trans (ite_eq_right hrl).symm

end OldTerm

end CoreLean.WilsonLoop

end
