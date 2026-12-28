module

public import CoreLean.WilsonLoop.Core.JoinedGood
public import CoreLean.WilsonLoop.Core.JoinedMoves

@[expose] public section

/-!
# The bounds of the functions of the old terms at the arguments of a step

Core, `prop:boundary-potentials-pairs`(i): the function of the move is bounded by `B₀ e^{-κd(X)}` for a boundary term, and two of its values differ by at most `B₀𝒩` for a
relic term. A boundary term has its bound on its whole domain. The bound of a relic term holds along the families of the constructions only; at an argument of a step it is a
condition, which holds at the joined pairs and, with a larger constant, near them.

* `OldTerm.IsLe`: the function of the term is at most `K_b` at the forms with numbers less than `t_*`.
* `OldTerm.guardedFam_fn`: with this bound the function is a guarded family, the hypothesis on the terms in `BoundarySetting`.
* `OldTerm.isLe_of_isBounded`: the bound of a boundary term.
* `OldTerm.eventually_isLe`: the bound near an argument, with a larger constant and a smaller `t_*`.
* `EvalFamilyIn`: the families of the constructions and their transforms by `G`, read at the interior bonds; "restrictions, holomorphic substitutions and simultaneous
  `G`-transforms retain the original family" (Core, `def:other-terms`).
* `OldTerm.isLe_of_joined`, `OldTerm.isGoodAt_isLe`: the bound `K` of the variation of a relic term at a representative of the transform of a joined pair, and the condition near it.
-/

open Set Filter

open scoped Classical Matrix Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open RetainedUnit Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge RetainedVariational MultiscaleAverages
  LatticePaths RelativeAverage AxialReference WalkLocal BlockFormDirichlet PairConcrete RemainderLocal BlockPaths
  AverageHolo ParamExp WalkFamilies WalkBridge RetainedSmallField SequenceOperators RetainedAdmissiblePair

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {hG : G.LieInput} {S : SeqDom} {j n : ℕ} {h₀ : ℕ} {c C α : ℝ} {Par : Type*}
  {o : OldTerm N S n Par} {hj : o.j ≤ j} {fl : ScaleForms N (SequenceAverages.N0 S)} {p : Par} {Xd Zs : Set (Tor (ellT S.L S.mT))} {β ts E Kb : ℝ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

variable (hG) in
/-- **The function of the term is at most `K_b`** at the forms with values in `𝔤^c` whose numbers on `X_d` are less than `t_*`, and on `Z_s` less than `t_*E`. -/
def OldTerm.IsLe (o : OldTerm N S n Par) (hj : o.j ≤ j) (fl : ScaleForms N (SequenceAverages.N0 S)) (p : Par) (Xd Zs : Set (Tor (ellT S.L S.mT))) (β ts E Kb : ℝ)
    (x : RepArgs N (SequenceAverages.N0 S) j) : Prop :=
  ∀ H : Form1 N (SequenceAverages.N0 S), (∀ ν y, H ν y ∈ G.lieC) → ∀ t < ts, FieldBounds S Xd n x.U β t H → FieldBounds S Zs n x.U β (t * E) H →
    ‖o.fn hG hj fl p Xd x H‖ ≤ Kb

/-- **The function of an old term at an argument is a guarded family** with its bound. -/
theorem OldTerm.guardedFam_fn (K : MoveConst G h₀ c C) (hSq : MoveSeq h₀ (oldSeq S n)) (hle : G.carrier ≤ G.complexified) (ho : o.IsShaped G) (hE : 0 < E)
    {x : RepArgs N (SequenceAverages.N0 S) j} (hx : o.IsRead hG hj c α fl p Xd Zs β ts E x) (h : o.IsLe hG hj fl p Xd Zs β ts E Kb x) :
    GuardedFam hG S Xd Zs n β x.U ts E (o.fn hG hj fl p Xd x) Kb where
  holo _ hH _ ht h1 h2 := by
    obtain ⟨𝒟, 𝔘, Ω, ρ, adm, anchors, hB, hX, -⟩ := ho.shape
    exact (boundaryMoveFn_analyticAt_of_fieldBounds K hSq hG hle hB hX hx.support fl p hx.D_mem hx.r_mem hx.field hE
      (fun H hH t ht h1 h2 => ⟨(hx.dom H hH t ht h1 h2).1, (hx.dom H hH t ht h1 h2).2.1⟩) hH ht h1 h2).sub analyticAt_const
  bound := h

/-- **The bound of a boundary term** holds at every argument at which the term is defined. -/
theorem OldTerm.isLe_of_isBounded {𝒟 : Set (Finset o.π.Idx)} {𝔘 : (X : Finset o.π.Idx) → Set (PairOn N (o.B.support X))}
    {Ω : ℕ → Finset (Site (SequenceAverages.N0 (oldSeq S n)))} {ρ : BoundaryRadii} {adm : Finset o.π.Idx → Set (Site (SequenceAverages.N0 (oldSeq S n)) → (Matrix (Fin N) (Fin N) ℂ)ˣ)}
    {B₀ κ : ℝ} (hB : o.B.IsBounded G 𝒟 𝔘 Ω ρ o.geo o.Sd adm B₀ κ) (hX : o.X ∈ 𝒟) (hr : ¬ o.relic) {x : RepArgs N (SequenceAverages.N0 S) j}
    (hx : o.IsRead hG hj c α fl p Xd Zs β ts E x) : o.IsLe hG hj fl p Xd Zs β ts E (B₀ * Real.exp (-κ * o.π.linSize o.X)) x := fun H hH t ht h1 h2 => by
  have k := hB.norm_le o.X hX fl p _ (hx.dom H hH t ht h1 h2).2.1
  unfold OldTerm.fn
  rw [ite_eq_right hr, sub_zero]
  exact k

/-- **The bound near an argument**: it holds with every larger constant and every smaller `t_*`, uniformly in the forms. -/
theorem OldTerm.eventually_isLe (K : MoveConst G h₀ c C) (hSq : MoveSeq h₀ (oldSeq S n)) (hle : G.carrier ≤ G.complexified) (hN : 2 * (S.L ^ n + 2) < SequenceAverages.N0 S)
    (ho : o.IsShaped G) (hE : 0 < E) (hZs : Zs ⊆ Xd) {x₀ : RepArgs N (SequenceAverages.N0 S) j} {z₀ : RepCoords hG (SequenceAverages.N0 S) j}
    (hx : ∀ᶠ z in 𝓝 z₀, o.IsRead hG hj c α fl p Xd Zs β ts E (x₀.ofCoords z)) (h0 : o.IsLe hG hj fl p Xd Zs β ts E Kb (x₀.ofCoords z₀)) {Kb' ts' : ℝ} (hK : Kb < Kb')
    (hts : ts' < ts) : ∀ᶠ z in 𝓝 z₀, o.IsLe hG hj fl p Xd Zs β ts' E Kb' (x₀.ofCoords z) := by
  obtain ⟨W, hW, hWo, hz₀⟩ := eventually_nhds_iff.1 hx
  -- the fields, cut off outside `X_d`, form a compact set
  obtain ⟨cut, hcut⟩ : ∃ cut : Form1 N (SequenceAverages.N0 S) → Form1 N (SequenceAverages.N0 S),
      cut = fun H μ y => if y ∈ bondsOf (fineSet S Xd) μ then H μ y else 0 := ⟨_, rfl⟩
  have hcut1 : ∀ H μ, ∀ y ∈ bondsOf (fineSet S Xd) μ, cut H μ y = H μ y := fun H μ y hy => by rw [hcut]; exact ite_eq_left hy
  have hsn := Lattices.sp_pos (k := S.k) S.Lpos n
  obtain ⟨𝒦, h𝒦⟩ : ∃ 𝒦 : Set (Form1 N (SequenceAverages.N0 S)), 𝒦 = ({H | FieldBounds S Xd n x₀.U β ts' H} ∩ {H | FieldBounds S Zs n x₀.U β (ts' * E) H}) ∩
      ({H | ∀ ν y, H ν y ∈ G.lieC} ∩ Metric.closedBall 0 (|ts'| / sp S.L S.k n)) := ⟨_, rfl⟩
  have hcl : IsClosed {H : Form1 N (SequenceAverages.N0 S) | ∀ ν y, H ν y ∈ G.lieC} := by
    have e : {H : Form1 N (SequenceAverages.N0 S) | ∀ ν y, H ν y ∈ G.lieC} =
        ⋂ ν, ⋂ y, (fun H : Form1 N (SequenceAverages.N0 S) => H ν y) ⁻¹' (G.lieCSubmodule hG : Set Mat) := by
      ext H; simp only [Set.mem_iInter]; rfl
    rw [e]
    exact isClosed_iInter fun ν => isClosed_iInter fun y => (Submodule.isClosed_of_finiteDimensional _).preimage
      ((continuous_apply y).comp (continuous_apply ν))
  have hcomp : IsCompact 𝒦 := by
    rw [h𝒦]
    exact ((isCompact_closedBall _ _).inter_left hcl).inter_left ((isClosed_fieldBounds Xd n x₀.U β ts').inter (isClosed_fieldBounds Zs n x₀.U β (ts' * E)))
  have hmem : ∀ H : Form1 N (SequenceAverages.N0 S), (∀ ν y, H ν y ∈ G.lieC) → FieldBounds S Xd n x₀.U β ts' H → FieldBounds S Zs n x₀.U β (ts' * E) H → cut H ∈ 𝒦 := fun H hH hb hb' => by
    rw [h𝒦]
    refine ⟨⟨FieldBounds.congr hN (fun μ y hy => (hcut1 H μ y hy).symm) hb, FieldBounds.congr hN (fun μ y hy => (hcut1 H μ y ⟨hZs hy.1, hZs hy.2⟩).symm) hb'⟩, fun ν y => ?_, ?_⟩
    · rw [hcut]
      show (if y ∈ bondsOf (fineSet S Xd) ν then H ν y else 0) ∈ G.lieC
      split_ifs
      · exact hH ν y
      · exact (G.lieCSubmodule hG).zero_mem
    · rw [mem_closedBall_zero_iff]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun ν => (pi_norm_le_iff_of_nonneg (by positivity)).2 fun y => ?_
      rw [hcut]
      show ‖(if y ∈ bondsOf (fineSet S Xd) ν then H ν y else 0)‖ ≤ _
      split_ifs with hy
      · rw [le_div_iff₀ hsn, mul_comm]
        have h1 : ‖H ν y‖ ≤ sup1On S Xd H :=
          le_supOn (P := fun q : Fin 4 × Site (SequenceAverages.N0 S) => q.2 ∈ bondsOf (fineSet S Xd) q.1) (f := fun q => ‖H q.1 q.2‖) (a := (ν, y)) hy
        exact ((mul_le_mul_of_nonneg_left h1 hsn.le).trans hb.sup).trans (le_abs_self ts')
      · rw [norm_zero]; positivity
  have hev : ∀ᶠ z in 𝓝 z₀, ∀ H ∈ 𝒦, ‖o.fn hG hj fl p Xd (x₀.ofCoords z) H‖ < Kb' := by
    refine hcomp.eventually_forall_of_forall_eventually (P := fun z H => ‖o.fn hG hj fl p Xd (x₀.ofCoords z) H‖ < Kb') fun H hH => ?_
    rw [h𝒦] at hH
    have h1 := (OldTerm.fn_analyticAt K hSq hle ho hE hWo (fun z hz => hW z hz) hz₀ hH.2.1 hts hH.1.1 hH.1.2).continuousAt.norm
    exact h1.eventually_lt continuousAt_const ((h0 H hH.2.1 ts' hts hH.1.1 hH.1.2).trans_lt hK)
  refine hev.mono fun z hz H hH t ht f1 f2 => ?_
  have h1 := hz _ (hmem H hH (f1.mono_h ht.le) (f2.mono_h (mul_le_mul_of_nonneg_right ht.le hE.le)))
  have e : o.fn hG hj fl p Xd (x₀.ofCoords z) (cut H) = o.fn hG hj fl p Xd (x₀.ofCoords z) H :=
    congrArg (· - _) (boundaryMoveFn_reads (S := oldSeq S n) hG fun b hb => hcut1 H b.1 b.2 hb)
  rw [e] at h1
  exact h1.le

/-- **The families along which two values of a relic term are compared, and their transforms** by a gauge transformation `u` with values in `G`: on the set `Y` the pairs are,
at the bonds and in the second entry at the interior bonds, the transforms by `u` of pairs of `𝔈_j(X; θρ)` with one gauge field `V`, and a real pair of this set with the gauge field `V` lies in the
domain `Dom` of the term, with a rotation and a boundary field. -/
def EvalFamilyIn (Q : PairSetting hG S) (ρ : StepRadii) (𝓡 : Set (Root S N)) (j : ℕ) (Ω : ℕ → Set (Tor (ellT S.L S.mT)))
    (X : Set (Tor (ellT S.L S.mT))) (Y : Finset (Site (SequenceAverages.N0 S)))
    (Dom : Set (PairOn N Y × (Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) × (Fin j → Form1 N (SequenceAverages.N0 S))))
    (φ : PolydiscFamily (PairOn N Y × (Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) × (Fin j → Form1 N (SequenceAverages.N0 S)))) : Prop :=
  ∃ (u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ) (V : Config N (SequenceAverages.N0 S)), (∀ y, u y ∈ G.carrier) ∧
    (∀ s ∈ φ.domain, ∃ P' : PairData S N, PairData.IsJoined Q ρ 𝓡 .strict P' ∧ P'.j = j ∧ P'.Ω = Ω ∧ P'.X = X ∧ P'.U = V ∧
      (φ.toFun s).1.EqInner ((pairRestrict Y (P'.Ub, P'.J)).gauge u)) ∧ BoundaryRead.RealPoint Q ρ 𝓡 j Ω X Y V Dom

/-- **The moved pair over a representative of the transform of a pair** `(𝐔, 𝐉)` is the transform of the moved pair of `(𝐔, 𝐉)`, on the bonds and in the second entry on the
interior bonds of the support. -/
theorem triple_eqInner_move {x : RepArgs N (SequenceAverages.N0 S) j} {u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hu : ∀ y, u y ∈ G.carrier)
    {Y : Finset (Site (SequenceAverages.N0 S))} {Ub : Config N (SequenceAverages.N0 S)} {J : Form1 N (SequenceAverages.N0 S)}
    (hxU : ∀ μ y, y ∈ Y → y + unit _ μ ∈ Y → x.config (aC S) μ y = Ub.gauge u μ y)
    (hxJ : ∀ μ y, IsInteriorBond S (Y : Set (Site (SequenceAverages.N0 S))) μ y → x.current (aC S) μ y = Ad (u y) (J μ y))
    (W : Set (Fin 4 × Site (SequenceAverages.N0 S))) (Sb : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 S))) {i : ℕ} (r : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)
    (h : Fin i → Form1 N (SequenceAverages.N0 S)) {H : Form1 N (SequenceAverages.N0 S)} (hH : ∀ ν y, H ν y ∈ G.lieC) :
    (boundaryTriple (S := S) hG x.U x.A (x.current (aC S) - CoreLean.current (aC S) hG (x.config (aC S))) W Y Sb r h (AdF1 u H)).1.EqInner
      ((pairRestrict Y (moveC Ub (aC S • cutForm W H), CoreLean.current (aC S) hG (moveC Ub (aC S • cutForm W H)) + (J - CoreLean.current (aC S) hG Ub))).gauge u) := by
  have hH' : ∀ ν y, AdF1 u H ν y ∈ G.lieC := fun ν y => GaugeGroup.Ad_mem_lieC_of_mem (hu y) (hH ν y)
  have e0 : moveForm hG S W (AdF1 u H) = AdF1 u (cutForm W H) := by
    rw [moveForm_of_mem hH']
    funext μ y
    by_cases hy : (μ, y) ∈ W
    · exact (ite_eq_left hy).trans (congrArg (Ad (u y)) (ite_eq_left hy).symm)
    · exact (ite_eq_right hy).trans ((BlockAverageTransports.Ad_zero _).symm.trans (congrArg (Ad (u y)) (ite_eq_right hy).symm))
  obtain ⟨V, hV⟩ : ∃ V, V = moveC Ub (aC S • cutForm W H) := ⟨_, rfl⟩
  -- the moved configurations on the bonds of `Y`
  have e1 : ∀ μ y, y ∈ Y → y + unit _ μ ∈ Y → moveC (x.config (aC S)) (aC S • AdF1 u (cutForm W H)) μ y = V.gauge u μ y := fun μ y a1 a2 => by
    rw [hV]
    refine Eq.trans ?_ (congrFun (congrFun (moveC_gauge_smul (S := S) Ub (cutForm W H) u) μ) y)
    exact congrArg (expU (Complex.I • (aC S • AdF1 u (cutForm W H)) μ y) * ·) (hxU μ y a1 a2)
  rw [← hV]
  refine ⟨funext fun b => ?_, fun b hb => ?_⟩
  · change moveC (x.config (aC S)) (aC S • moveForm hG S W (AdF1 u H)) b.1.1 b.1.2 = V.gauge u b.1.1 b.1.2
    rw [e0]
    exact e1 _ _ (mem_bondsIn.1 b.2).1 (mem_bondsIn.1 b.2).2
  · have hb' := isInteriorBond_of_mem (S := S) hb
    have k1 := current_congr_interior (S := S) hG (U := moveC (x.config (aC S)) (aC S • AdF1 u (cutForm W H))) (U' := V.gauge u) (fun ν z hz => e1 ν z hz.1 hz.2) hb'
    have k2 := current_congr_interior (S := S) hG (U := x.config (aC S)) (U' := Ub.gauge u) (fun ν z hz => hxU ν z hz.1 hz.2) hb'
    have k3 := congrFun (congrFun (current_gauge_of_mem_carrier (aC S) hG V hu) b.1.1) b.1.2
    have k4 := congrFun (congrFun (current_gauge_of_mem_carrier (aC S) hG Ub hu) b.1.1) b.1.2
    change CoreLean.current (aC S) hG (moveC (x.config (aC S)) (aC S • moveForm hG S W (AdF1 u H))) b.1.1 b.1.2 + (x.current (aC S) b.1.1 b.1.2 -
      CoreLean.current (aC S) hG (x.config (aC S)) b.1.1 b.1.2) = Ad (u b.1.2) (CoreLean.current (aC S) hG V b.1.1 b.1.2 + (J b.1.1 b.1.2 - CoreLean.current (aC S) hG Ub b.1.1 b.1.2))
    rw [e0, k1, k2, k3, k4, hxJ _ _ hb', Ad_add, Ad_sub]
    rfl

variable {R' : ℕ} {hR' : 1 ≤ R'} {Ω' : ℕ → Set (Tor (ellT S.L S.mT))} {h0 : Ω' 0 = univ} {h1 : ∀ j, Ω' (j + 1) ⊆ Ω' j} {h2 : ∀ j, S.k < j → Ω' j = ∅}
  {h3 : ∀ j, 1 ≤ j → j ≤ S.k → ∃ C : Set (Tor (ellT S.L S.mT)),
    C ⊆ Lat (ellT S.L S.mT) ((S.L ^ S.mM : ℕ) * sp S.L S.k j) ∧ Ω' j = ⋃ c ∈ C, cell ((S.L ^ S.mM : ℕ) * sp S.L S.k j) c}
  {h4 : ∀ j, 1 ≤ j → j < S.k → (Ω' j)ᶜ.Nonempty → (Ω' (j + 1)).Nonempty → ((R' * S.L ^ S.mM : ℕ) : ℝ) * sp S.L S.k j < setDist (Ω' j)ᶜ (Ω' (j + 1))}

set_option hygiene false in
local notation "S'" => setDomains S R' hR' Ω' h0 h1 h2 h3 h4

variable {Q : PairSetting hG (S')} {ρ : StepRadii} {𝓡 : Set (Root (S') N)} {P : PairData (S') N} {Ω : ℕ → Set (Tor (ellT S.L S.mT))} {X : Set (Tor (ellT S.L S.mT))}

/-- **The bound of a relic term at a representative of the transform of a joined pair** (`prop:boundary-potentials-pairs`(i)): two values of the function of the move differ by at
most `B₀𝒩`, since the moved pairs along a line form a family of the constructions, transformed by `u`. -/
theorem OldTerm.isLe_of_joined (K : MoveConst G h₀ c C) (hSq : MoveSeq h₀ (oldSeq S n)) (hnk : n ≤ S.k) (hbig : 2 * (S.L ^ n + 2) < SequenceAverages.N0 S)
    {𝒟 : Set (Finset o.π.Idx)} (hX : o.X ∈ 𝒟) (hr : o.relic) {𝔘 : (X : Finset o.π.Idx) → Set (PairOn N (o.B.support X))} {Ωb : ℕ → Finset (Site (SequenceAverages.N0 (oldSeq S n)))}
    {rb : BoundaryRadii} {adm : Finset o.π.Idx → Set (Site (SequenceAverages.N0 (oldSeq S n)) → (Matrix (Fin N) (Fin N) ℂ)ˣ)} {𝒜 : Set (PolydiscFamily (PairOn N (o.B.support o.X) × (Site (SequenceAverages.N0 (oldSeq S n)) → (Matrix (Fin N) (Fin N) ℂ)ˣ) ×
      (Fin o.j → Form1 N (SequenceAverages.N0 (oldSeq S n)))))} {Kr : ℝ}
    (hB : o.B.IsBoundaryShape G 𝒟 𝔘 Ωb rb o.geo o.Sd adm) (hvar : o.B.VariesBy o.X 𝒜 Kr)
    (h𝒜 : ∀ φ, EvalFamilyIn Q ρ 𝓡 o.j Ω X (o.B.support o.X) (o.B.domain o.X fl p) φ → φ ∈ 𝒜)
    {ts' : ℝ} (M : MovePair Q ρ 𝓡 P n o.j Ω X Xd ts' E) (hreal : BoundaryRead.RealPoint Q ρ 𝓡 o.j Ω X (o.B.support o.X) P.U (o.B.domain o.X fl p))
    {x : RepArgs N (SequenceAverages.N0 S) j} {u : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ} (hu : ∀ y, u y ∈ G.carrier)
    (hxV : ∀ μ y, (μ, y) ∈ bondsSet S Xd → x.U μ y = P.U.gauge u μ y)
    (hxU : ∀ μ y, y ∈ o.B.support o.X → y + unit _ μ ∈ o.B.support o.X → x.config (aC S) μ y = P.Ub.gauge u μ y)
    (hxJ : ∀ μ y, IsInteriorBond (oldSeq S n) (o.B.support o.X : Set (Site (SequenceAverages.N0 (oldSeq S n)))) μ y → x.current (aC S) μ y = Ad (u y) (P.J μ y))
    (hts : ts ≤ ts') (hx : o.IsRead hG hj c α fl p Xd Zs Q.βd ts E x) : o.IsLe hG hj fl p Xd Zs Q.βd ts E Kr x := by
  unfold OldTerm.IsRead at hx
  have hle := M.complexified
  obtain ⟨v, hv⟩ : ∃ v : Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ, v = fun y => (u y)⁻¹ := ⟨_, rfl⟩
  have hvG : ∀ y, v y ∈ G.carrier := fun y => by rw [hv]; exact G.carrier.inv_mem (hu y)
  -- the fields of the pair on the lattice of `S`
  obtain ⟨V, hV⟩ : ∃ V : Config N (SequenceAverages.N0 S), V = P.U := ⟨_, rfl⟩
  obtain ⟨Ub, hUb⟩ : ∃ Ub : Config N (SequenceAverages.N0 S), Ub = P.Ub := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J : Form1 N (SequenceAverages.N0 S), J = P.J := ⟨_, rfl⟩
  have hV' : ∀ μ y, (μ, y) ∈ bondsSet S Xd → V μ y = x.U.gauge v μ y := fun μ y hy => by
    have k : x.U μ y = u y * V μ y * (u (y + unit (SequenceAverages.N0 S) μ))⁻¹ := by rw [hV]; exact hxV μ y hy
    change V μ y = v y * x.U μ y * (v (y + unit (SequenceAverages.N0 S) μ))⁻¹
    rw [k, hv]
    group
  have key := guardedFam_moveFn_sub (α := α) K hSq hG hle hB hX hvar hx.support fl p hx.D_mem (W := bondsSet S Xd) hx.r_mem hx.field M.E_pos
    (fun H hH t ht h1 h2 => ⟨(hx.dom H hH t ht h1 h2).1, (hx.dom H hH t ht h1 h2).2.1⟩) (fun H hH t R hR hRt f1 _ => h𝒜 _ ⟨u, P.U, hu, fun s hs => ?_, hreal⟩)
  · intro H hH t ht h1 h2
    have k := key.bound H hH t ht h1 h2
    unfold OldTerm.fn
    rw [ite_eq_left hr]
    exact k
  · change Fin 1 → ℂ at s
    have hs1 : ‖s 0‖ < R := by
      have hs2 : dist (s 0) 0 < R := hs (0 : Fin 1) (Set.mem_univ _)
      rwa [dist_zero_right] at hs2
    have hH' : ∀ ν y, (s 0 • H) ν y ∈ G.lieC := fun ν y => (G.lieCSubmodule hG).smul_mem _ (hH ν y)
    obtain ⟨H₀, hH₀⟩ : ∃ H₀ : Form1 N (SequenceAverages.N0 S), H₀ = AdF1 v (s 0 • H) := ⟨_, rfl⟩
    have e1 : AdF1 u H₀ = s 0 • H := by
      rw [hH₀, hv]
      funext μ y
      change Ad (u y) (Ad (u y)⁻¹ ((s 0 • H) μ y)) = (s 0 • H) μ y
      rw [← Ad_mul, mul_inv_cancel, Ad_one]
    have hH₀m : ∀ ν y, H₀ ν y ∈ G.lieC := fun ν y => by rw [hH₀]; exact GaugeGroup.Ad_mem_lieC_of_mem (hvG y) (hH' ν y)
    have g1 : FieldBounds S Xd n V Q.βd (R * t) H₀ := by rw [hH₀]; exact (f1.smul hs1.le).gauge hnk hbig hvG fun μ y hy => hV' μ y hy
    refine ⟨_, M.joined hH₀m (hRt.trans hts) (fieldBounds_setDomains (by rw [← hV]; exact g1)), rfl, rfl, rfl, rfl, ?_⟩
    have k1 := triple_eqInner_move (hG := hG) (x := x) (Ub := Ub) (J := J) hu (fun μ y a1 a2 => by rw [hUb]; exact hxU μ y a1 a2) (fun μ y hy => by rw [hJ]; exact hxJ μ y hy)
      (bondsSet S Xd) (o.geo.boundaryBondsIn o.Sd (o.B.support o.X)) x.r (fun i => x.h (Fin.castLE hj i)) hH₀m
    rw [e1] at k1
    have k5 : (P.move hG o.j Ω X (cutForm (bondsSet S Xd) H₀) 0).J =
        CoreLean.current (aC S) hG (moveC Ub (aC S • cutForm (bondsSet S Xd) H₀)) + (J - CoreLean.current (aC S) hG Ub) := by
      have k6 : expMul (aC S) (cutForm (bondsSet S Xd) H₀) Ub = moveC Ub (aC S • cutForm (bondsSet S Xd) H₀) := by
        funext μ y
        change expU ((Complex.I * aC S) • cutForm (bondsSet S Xd) H₀ μ y) * Ub μ y = expU (Complex.I • (aC S • cutForm (bondsSet S Xd) H₀ μ y)) * Ub μ y
        rw [mul_smul]
      rw [← k6, hUb, hJ]
      exact PairData.move_J_eq (S := S') P (hG := hG) (add_sub_cancel _ _).symm (cutForm (bondsSet S Xd) H₀)
    have k7 : (P.move hG o.j Ω X (cutForm (bondsSet S Xd) H₀) 0).Ub = moveC Ub (aC S • cutForm (bondsSet S Xd) H₀) := by rw [hUb]; rfl
    exact Eq.mpr (congrArg₂ (fun (V' : Config N (SequenceAverages.N0 S)) (J' : Form1 N (SequenceAverages.N0 S)) => PairOn.EqInner (n := SequenceAverages.N0 S) _
      ((pairRestrict (o.B.support o.X) (V', J')).gauge u)) k7 k5) k1

/-- **The bound of a relic term near the representatives of a joined pair**: with a factor larger than one, on the forms with a smaller `t_*` than those at which the term is
defined there (`OldTerm.isGoodAt`). -/
theorem OldTerm.isGoodAt_isLe {i : ℕ} {hj : o.j ≤ i} (K : MoveConst G h₀ c C) (hSq : MoveSeq h₀ (oldSeq S n)) (hnk : n ≤ S.k) (hbig : 2 * (S.L ^ n + 2) < SequenceAverages.N0 S)
    (ho : o.IsShaped G) (hZs : Zs ⊆ Xd) {𝒟 : Set (Finset o.π.Idx)} (hX : o.X ∈ 𝒟) (hr : o.relic) {𝔘 : (X : Finset o.π.Idx) → Set (PairOn N (o.B.support X))}
    {Ωb' : ℕ → Finset (Site (SequenceAverages.N0 (oldSeq S n)))} {rb' : BoundaryRadii}
    {adm : Finset o.π.Idx → Set (Site (SequenceAverages.N0 (oldSeq S n)) → (Matrix (Fin N) (Fin N) ℂ)ˣ)} {𝒜 : Set (PolydiscFamily (PairOn N (o.B.support o.X) ×
      (Site (SequenceAverages.N0 (oldSeq S n)) → (Matrix (Fin N) (Fin N) ℂ)ˣ) × (Fin o.j → Form1 N (SequenceAverages.N0 (oldSeq S n)))))} {Kr : ℝ}
    (hB : o.B.IsBoundaryShape G 𝒟 𝔘 Ωb' rb' o.geo o.Sd adm) (hvar : o.B.VariesBy o.X 𝒜 Kr)
    (h𝒜 : ∀ φ, EvalFamilyIn Q ρ 𝓡 o.j Ω X (o.B.support o.X) (o.B.domain o.X fl p) φ → φ ∈ 𝒜)
    {ts₁ ts' : ℝ} (M : MovePair Q ρ 𝓡 P n o.j Ω X Xd ts E) (hreal : BoundaryRead.RealPoint Q ρ 𝓡 o.j Ω X (o.B.support o.X) P.U (o.B.domain o.X fl p))
    {Y W : Finset (Site (SequenceAverages.N0 S))} {Yt Ys : Set (Tor (ellT S.L S.mT))} {t₀ ν₁ γ₀ : ℝ} {Rb : Fin i → Set (Fin 4 × Site (SequenceAverages.N0 S))}
    {Ωb : ℕ → Finset (Site (SequenceAverages.N0 S))} {rb : BoundaryRadii} {Sb : ℕ → Set (Fin 4 × Site (SequenceAverages.N0 S))}
    {ad : Set (Site (SequenceAverages.N0 S) → (Matrix (Fin N) (Fin N) ℂ)ˣ)} {F : BaseForms N (S')} (hsup : o.B.support o.X ⊆ Y ∩ W) (hXd : Xd ⊆ P.X)
    (hread : IsGoodAt Q {x | o.IsRead hG hj c α fl p Xd Zs Q.βd ts₁ E x} Y W Rb Yt Ys t₀ ν₁ γ₀ Ωb rb Sb ad P F) (hts₁ : ts₁ ≤ ts) (hts' : ts' < ts₁) {Kb' : ℝ} (hK : Kr < Kb') :
    IsGoodAt Q {x | o.IsLe hG hj fl p Xd Zs Q.βd ts' E Kb' x} Y W Rb Yt Ys t₀ ν₁ γ₀ Ωb rb Sb ad P F := by
  intro r h hra hrot hh u hu hur x hx hst hxr hxh hxU
  have hev := hread r h hra hrot hh u hu hur x hx hst hxr hxh hxU
  have e0 : x.ofCoords (x.coords hG) = x := RepArgs.ofCoords_coords hx.A_mem hx.p_mem hxh
  have hx1 : o.IsRead hG hj c α fl p Xd Zs Q.βd ts₁ E x := by
    have k := hev.self_of_nhds
    rw [e0] at k
    exact k
  refine OldTerm.eventually_isLe K hSq M.complexified hbig ho M.E_pos hZs hev ?_ hK hts'
  rw [e0]
  refine OldTerm.isLe_of_joined K hSq hnk hbig hX hr hB hvar h𝒜 M hreal hu (fun μ y hy => (hxU μ y ⟨hXd hy.1, hXd hy.2⟩).1) (fun μ y a1 a2 => ?_) (fun μ y hy => ?_) hts₁ hx1
  · have e2 : (μ, y) ∈ bondsIn (Y ∩ W) := mem_bondsIn.2 ⟨hsup a1, hsup a2⟩
    have e3 : (μ, y) ∈ bondsIn Y := bondsIn_mono Finset.inter_subset_left e2
    exact (hx.eq_U ⟨(μ, y), e3⟩ e2).symm.trans (ite_eq_left e2)
  · have e1 := innerBondsIn_mono hsup (RepArgs.mem_innerBondsIn_of_isInteriorBond (S := S) hy)
    have e2 := innerBondsIn_subset_bondsIn _ e1
    have e3 : (μ, y) ∈ bondsIn Y := bondsIn_mono Finset.inter_subset_left e2
    exact (hx.eq_J ⟨(μ, y), e3⟩ e2 e1).symm.trans (ite_eq_left ⟨e2, e1⟩)

end CoreLean.WilsonLoop

end
