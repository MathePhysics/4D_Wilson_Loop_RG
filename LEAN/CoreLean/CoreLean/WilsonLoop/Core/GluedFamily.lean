module

public import CoreLean.WilsonLoop.Core.GluedFamilyRegular
public import CoreLean.WilsonLoop.Core.GluedPair
public import CoreLean.WilsonLoop.Core.ZoneCutoffGeometry

/-!
# The holomorphic family of the third pair

Core `prop:third-pair`, `eq:third-pair-entry` and `prop:membership-chain`. The domain of the
parameter can be any open set, in particular a neighbourhood of the segment from `-i` to `i`.
The distance hypotheses follow from `ZoneBand.zoneCover` and `ZoneBand.zoneRoom`.
Both cut-offs, the gauge field and the domains are independent of the parameter.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators Transports LatticePaths LatticeKappa Blocks
  WalkLocal PairConcrete

namespace ZoneSetup

variable {C : CubeSystem} {he : C.eM ≤ C.mT} {R : ℕ} [NeZero R]
  {D : DomainSeq C.toScales C.eM he R} {N : ℕ} {G : GaugeGroup N}

variable (P : ZoneSetup D G)

/-- The second forms of the common current. The inner cut-off acts on the forms only. -/
def joinedSecond (B : Values N C.size) :=
  B.Fi.offDiag.glue (P.second B).offDiag (C.spacing 0 : ℂ) P.U P.θ

/-- The input clauses at a complex parameter, on the cells read by the explicit conditions. -/
structure AnalyticInputs (V : ℂ → Values N C.size) (z : ℂ) : Prop where
  v : ∀ x ∈ P.E, AnalyticAt ℂ (fun t ↦ ((V t).v x : Matrix (Fin N) (Fin N) ℂ)) z
  Ao : ∀ b ∈ bondsIn P.O, AnalyticAt ℂ (fun t ↦ (V t).Ao b.1 b.2) z
  Ai : ∀ b ∈ bondsIn P.I, AnalyticAt ℂ (fun t ↦ (V t).Ai b.1 b.2) z
  Fo : SecondEntryForms.IsAnalyticOn P.O (fun t ↦ (V t).Fo.offDiag) z
  Fi : SecondEntryForms.IsAnalyticOn P.I (fun t ↦ (V t).Fi.offDiag) z

/-- The input clauses at a real parameter. -/
structure RealInputs (B : Values N C.size) : Prop where
  v : ∀ x ∈ P.E, B.v x ∈ G.carrier
  Ao : ∀ b ∈ bondsIn P.O, B.Ao b.1 b.2 ∈ G.lie
  Ai : ∀ b ∈ bondsIn P.I, B.Ai b.1 b.2 ∈ G.lie
  Fo : B.Fo.offDiag.IsRealOn G P.O
  Fi : B.Fi.offDiag.IsRealOn G P.I

variable {P} [NeZero N] {T : Set ℂ} {V : ℂ → Values N C.size} {B : Values N C.size} {z : ℂ}

/-- The explicit conditions of the common pair (`prop:membership-chain`). -/
theorem Inputs.joined_explicit (H : P.Inputs B) :
    P.Holds P.X P.d (P.joined B) (P.joinedFirst B) (P.joinedSecond B) := by
  obtain ⟨hi,ho,hzi,hzo⟩ := H.pieces
  refine ExplicitConditions.glue D P.lie P.complex P.exponent.1 P.exponent.2
    (Ω := P.Ω) (X := P.X) (X₁ := P.I) (X₂ := P.O) (Z := P.Z) (χ := P.θ)
    (h := P.h) (W := P.joined B) (J := P.entry (P.joined B)) (U := P.U)
    (A := P.joinedFirst B) (A₁ := B.Ai) (A₂ := P.first B) (F₁ := B.Fi) (F₂ := P.second B)
    P.formCut.nonneg P.zero P.unique
    (fun i _ ↦ ⟨P.rad i, (P.small i).1, div_nonneg (P.rad i) P.pos.le⟩)
    hi ho hzi hzo P.factors P.margin P.formCut.mem_Icc P.formCut.abs_sub_le P.cover ?_ ?_
  · intro x hx μ
    rw [joinedFirst, ite_eq_right hx]
  · intro x hx μ
    rw [joinedFirst, ite_eq_left hx]

/-- Holomorphy of the three forms of the current. -/
theorem AnalyticInputs.analyticAt_joinedSecond (H : P.AnalyticInputs V z)
    (hT : IsOpen T) (hz : z ∈ T) (h : ∀ t ∈ T, P.Inputs (V t)) :
    SecondEntryForms.IsAnalyticOn P.X (fun t ↦ P.joinedSecond (V t)) z := by
  have hu := (h z hz).analyticAt_exponentForm (V := V) H.v
  have hW (b : Fin 4 × Site C.size) (hb : b ∈ bondsIn P.O) :=
    Holds.analyticAt_config (P := P) (W := fun t ↦ (V t).Wo) (A := fun t ↦ (V t).Ao)
      (F := fun t ↦ (V t).Fo) hT hz (fun t ht ↦ (h t ht).outer) hb (H.Ao b hb)
  have hs (x : Site C.size) {f : ℂ → Matrix (Fin N) (Fin N) ℂ} (hf : AnalyticAt ℂ f z) :
      AnalyticAt ℂ (fun t ↦ Ad (zoneTransition (P.exponentForm (V t)) x) (f t)) z :=
    SFBounds.Ad_analyticAt (W := fun t ↦ zoneTransition (P.exponentForm (V t)) x)
      (analyticAt_expU (hu x) Complex.I) hf
  have ho : SecondEntryForms.IsAnalyticOn P.O (fun t ↦ (P.second (V t)).offDiag) z := by
    simp only [second_offDiag]
    refine ⟨fun x μ ν hp ↦ hs x (H.Fo.K x μ ν hp), fun x hx ↦ hs x (H.Fo.ψ x hx),
      fun b hb ↦ ?_⟩
    exact analyticAt_twistedSecond_p (u := fun t ↦ P.exponentForm (V t))
      (J := fun t ↦ P.entry (V t).Wo) (F := fun t ↦ (V t).Fo.offDiag) (C.spacing 0) P.U hb hu
      (analyticAt_current_of_bondsIn (W := fun t ↦ (V t).Wo) _ P.lie hW hb) H.Fo.K H.Fo.ψ
  exact H.Fi.glue ho P.nearI P.nearO

/-- Reality of the three forms of the current. -/
theorem RealInputs.joinedSecond_real (H : P.RealInputs B) (h : P.Inputs B) :
    (P.joinedSecond B).IsRealOn G P.X := by
  have hU (μ : Fin 4) (x : Site C.size) : P.U μ x ∈ G.carrier := by
    have e := h.outer.real_mem μ (x.cast D.size_eq_N0)
    rwa [Config.cast_apply_cast] at e
  have hu := h.exponentForm_real H.v
  have hs (x : Site C.size) : zoneTransition (P.exponentForm B) x ∈ G.carrier :=
    GaugeGroup.expU_I_smul_mem (hu x)
  have hW (b : Fin 4 × Site C.size) (hb : b ∈ bondsIn P.O) :=
    Holds.config_real h.outer hb (H.Ao b hb)
  have ho : (P.second B).offDiag.IsRealOn G P.O := by
    rw [second_offDiag]
    refine ⟨fun x μ ν hp ↦ G.Ad_mem_lie (hs x) (H.Fo.K x μ ν hp),
      fun x hx ↦ G.Ad_mem_lie (hs x) (H.Fo.ψ x hx), fun b hb ↦ ?_⟩
    exact twistedSecond_p_mem_lie (J := P.entry B.Wo) (F := B.Fo.offDiag) P.lie (C.spacing 0)
      hU hb hu (current_mem_lie_of_bondsIn (W := B.Wo) _ P.lie hW hb) H.Fo.K H.Fo.ψ
  exact H.Fi.glue P.lie hU ho P.nearI P.nearO

/-- **One family of forms for the third pair** (`prop:third-pair`, `prop:membership-chain`).
The same formulae give the explicit conditions, holomorphy and reality at real parameters.
The numerical assumptions are listed in `ZoneSetup` and `ZoneAllowance`. -/
theorem gluedFamily (hT : IsOpen T) (h : ∀ t ∈ T, P.Inputs (V t))
    (ha : ∀ t ∈ T, P.AnalyticInputs V t)
    (hr : ∀ t ∈ T, t.im = 0 → P.RealInputs (V t)) :
    ∀ z ∈ T, P.Holds P.X P.d (P.joined (V z)) (P.joinedFirst (V z)) (P.joinedSecond (V z)) ∧
      (∀ b ∈ bondsIn P.X, AnalyticAt ℂ (fun t ↦ P.joinedFirst (V t) b.1 b.2) z) ∧
      SecondEntryForms.IsAnalyticOn P.X (fun t ↦ P.joinedSecond (V t)) z ∧
      (∀ b ∈ bondsIn P.X, AnalyticAt ℂ
        (fun t ↦ (P.joined (V t) b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) z) ∧
      (∀ b ∈ innerBondsIn P.X, AnalyticAt ℂ (fun t ↦ P.entry (P.joined (V t)) b.1 b.2) z) ∧
      (z.im = 0 →
        (∀ b ∈ bondsIn P.X, P.joinedFirst (V z) b.1 b.2 ∈ G.lie) ∧
        (P.joinedSecond (V z)).IsRealOn G P.X ∧
        (∀ b ∈ bondsIn P.X, P.joined (V z) b.1 b.2 ∈ G.carrier) ∧
        ∀ b ∈ innerBondsIn P.X, P.entry (P.joined (V z)) b.1 b.2 ∈ G.lie) := by
  intro z hz
  have k := ha z hz
  have hA := analyticAt_joinedFirst hT hz h k.v k.Ao k.Ai
  have hW (b : Fin 4 × Site C.size) (hb : b ∈ bondsIn P.X) :=
    Holds.analyticAt_config (P := P) (W := fun t ↦ P.joined (V t))
      (A := fun t ↦ P.joinedFirst (V t)) (F := fun t ↦ P.joinedSecond (V t))
      hT hz (fun t ht ↦ (h t ht).joined_explicit) hb (hA b hb)
  refine ⟨(h z hz).joined_explicit, hA, k.analyticAt_joinedSecond hT hz h, hW,
    fun b hb ↦ analyticAt_current_of_bondsIn (W := fun t ↦ P.joined (V t)) _ P.lie hW hb, ?_⟩
  intro he
  have l := hr z hz he
  have hA' := (h z hz).joinedFirst_real l.v l.Ao l.Ai
  have hW' (b : Fin 4 × Site C.size) (hb : b ∈ bondsIn P.X) :=
    Holds.config_real (h z hz).joined_explicit hb (hA' b hb)
  exact ⟨hA', l.joinedSecond_real (h z hz), hW',
    fun b hb ↦ current_mem_lie_of_bondsIn (W := P.joined (V z)) _ P.lie hW' hb⟩

end ZoneSetup

end CoreLean.WilsonLoop
