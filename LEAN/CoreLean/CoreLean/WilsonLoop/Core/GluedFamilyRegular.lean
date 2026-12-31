module

public import CoreLean.WilsonLoop.Core.FinerSecondOrder
public import CoreLean.WilsonLoop.Core.GluedFamilyPair
public import CoreLean.WilsonLoop.Core.TrivialCoordinates

/-!
# Dependence on the parameter before joining the second forms

Core `prop:third-pair` and `prop:membership-chain`. The fields on the bonds determine
the configurations over the fixed gauge field. The diagonal of a two-form is ignored.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices SeqDom SequenceAverages SequenceOperators Transports LatticePaths LatticeKappa Blocks
  WalkLocal PairConcrete

open scoped Topology

namespace ZoneSetup

variable {C : CubeSystem} {he : C.eM ≤ C.mT} {R : ℕ} [NeZero R]
  {D : DomainSeq C.toScales C.eM he R} {N : ℕ} {G : GaugeGroup N}

variable (P : ZoneSetup D G) (B : Values N C.size)

/-- The single first form of the pair. -/
def joinedFirst : Form1 N C.size :=
  fun μ x ↦ if P.θ x = 0 then P.first B μ x else B.Ai μ x

variable {P B} {z : ℂ} {T : Set ℂ} {V : ℂ → Values N C.size}
  {Y : Finset (Site C.size)} {d : ℕ → ℝ}

/-- Recover the configuration holomorphically from its first form on an open set. -/
theorem Holds.analyticAt_config {W : ℂ → Config N C.size} {A : ℂ → Form1 N C.size}
    {F : ℂ → SecondEntryForms N C.size} (hT : IsOpen T) (hz : z ∈ T)
    (H : ∀ t ∈ T, P.Holds Y d (W t) (A t) (F t)) {b : Fin 4 × Site C.size}
    (hb : b ∈ bondsIn Y) (hA : AnalyticAt ℂ (fun t ↦ A t b.1 b.2) z) :
    AnalyticAt ℂ (fun t ↦ (W t b.1 b.2 : Matrix (Fin N) (Fin N) ℂ)) z := by
  have k := analyticAt_expMul (a := (C.spacing 0 : ℂ)) (A := A) (U := fun _ ↦ P.U)
    hA analyticAt_const
  refine k.congr (Filter.eventually_of_mem (hT.mem_nhds hz) fun t ht ↦ ?_)
  have e := (H t ht).rep b.1 _ ((cast_mem_bondsOf_fineSet_iff (D.ef_preimage_toTorus Y)).2 hb)
  rw [D.aC_toSeqDom, Config.cast_apply_cast, Config.cast_apply_cast, Form1.cast_apply_cast] at e
  exact congrArg Units.val e.symm

/-- Reality of a configuration represented over the gauge field. -/
theorem Holds.config_real {W : Config N C.size} {A : Form1 N C.size} {F : SecondEntryForms N C.size}
    (H : P.Holds Y d W A F) {b : Fin 4 × Site C.size}
    (hb : b ∈ bondsIn Y) (hA : A b.1 b.2 ∈ G.lie) : W b.1 b.2 ∈ G.carrier := by
  have e := H.rep b.1 _ ((cast_mem_bondsOf_fineSet_iff (D.ef_preimage_toTorus Y)).2 hb)
  have hU := H.real_mem b.1 (b.2.cast D.size_eq_N0)
  rw [Config.cast_apply_cast] at hU
  rw [D.aC_toSeqDom, Config.cast_apply_cast, Config.cast_apply_cast, Form1.cast_apply_cast] at e
  rw [e]
  exact expMul_apply_mem_carrier (C.spacing 0) hA hU

/-- Holomorphy in the logarithm chart. -/
theorem Inputs.analyticAt_exponentForm (H : P.Inputs (V z))
    (hv : ∀ x ∈ P.E, AnalyticAt ℂ (fun t ↦ ((V t).v x : Matrix (Fin N) (Fin N) ℂ)) z)
    (x : Site C.size) : AnalyticAt ℂ (fun t ↦ P.exponentForm (V t) x) z := by
  exact (analyticAt_zoneLog (v := fun t ↦ (V t).v) hv
    (fun y hy ↦ (H.close y hy).2.trans_le P.chart.1) x).fun_const_smul

/-- The transition logarithm is real on the real axis. -/
theorem Inputs.exponentForm_real (H : P.Inputs B) (hv : ∀ x ∈ P.E, B.v x ∈ G.carrier)
    (x : Site C.size) : P.exponentForm B x ∈ G.lie := by
  apply G.smul_mem_lie
  by_cases hx : x ∈ P.E
  · rw [zoneLog, ite_eq_left hx]
    exact (P.chart.2 _ (H.close x hx).1 (H.close x hx).2).2 (hv x hx)
  · rw [zoneLog, ite_eq_right hx]
    exact G.zero_mem_lie

private theorem zoneNear {b : Fin 4 × Site C.size} {X : Finset (Site C.size)} (hb : b ∈ bondsIn X) (h : siteNbhd {b.2} 2 ∩ X ⊆ Y) :
    b ∈ bondsIn Y := mem_bondsIn.2
  ⟨h (Finset.mem_inter.2 ⟨subset_siteNbhd _ _ (Finset.mem_singleton_self _), (mem_bondsIn.1 hb).1⟩),
    h (Finset.mem_inter.2 ⟨mem_siteNbhd.2 ⟨_, Finset.mem_singleton_self _, (dinf_add_unit _ _).trans (by decide)⟩, (mem_bondsIn.1 hb).2⟩)⟩

private theorem Inputs.outerSmall (H : P.Inputs B) {b : Fin 4 × Site C.size}
    (hb : b ∈ bondsIn P.O) :
    ‖P.exponentForm B b.2‖ + ‖Ad (B.Wo b.1 b.2) (P.exponentForm B (b.2 + unit _ b.1))‖ < 1 / 10 ∧
    C.spacing 0 * ‖twistField (C.spacing 0) B.Wo (P.exponentForm B) b.1 b.2‖ +
      C.spacing 0 * ‖B.Ao b.1 b.2‖ < 1 / 10 :=
  ZoneRep.zoneSmall D P.zero H.outer (fun i ↦
    (mul_le_of_le_one_left (P.small i).1 (P.outer.factor i).2).trans
      ((P.small i).2.trans (by norm_num))) (fun i ↦ (P.twist i).2)
    (H.twistSize (Finset.Subset.refl _)) hb

/-- Holomorphy of the first form on every bond. -/
theorem analyticAt_joinedFirst [NeZero N] (hT : IsOpen T) (hz : z ∈ T)
    (H : ∀ t ∈ T, P.Inputs (V t))
    (hv : ∀ x ∈ P.E, AnalyticAt ℂ (fun t ↦ ((V t).v x : Matrix (Fin N) (Fin N) ℂ)) z)
    (ho : ∀ b ∈ bondsIn P.O, AnalyticAt ℂ (fun t ↦ (V t).Ao b.1 b.2) z)
    (hi : ∀ b ∈ bondsIn P.I, AnalyticAt ℂ (fun t ↦ (V t).Ai b.1 b.2) z)
    (b : Fin 4 × Site C.size) (hb : b ∈ bondsIn P.X) :
    AnalyticAt ℂ (fun t ↦ P.joinedFirst (V t) b.1 b.2) z := by
  by_cases hx : P.θ b.2 = 0
  · have h := zoneNear (b := b) hb (P.nearO _ (mem_bondsIn.1 hb).1 (by rw [hx]; norm_num))
    have hW := Holds.analyticAt_config (P := P) (W := fun t ↦ (V t).Wo) (A := fun t ↦ (V t).Ao)
      (F := fun t ↦ (V t).Fo) hT hz (fun t ht ↦ (H t ht).outer) h (ho b h)
    simp only [joinedFirst, ite_eq_left hx]
    exact analyticAt_twistedFirst (b := b) (W := fun t ↦ (V t).Wo) (A := fun t ↦ (V t).Ao)
      (u := fun t ↦ P.exponentForm (V t)) (C.spacing_pos 0) hW (ho b h)
      ((H z hz).analyticAt_exponentForm (V := V) hv) ((H z hz).outerSmall h)
  · simp only [joinedFirst, ite_eq_right hx]
    exact hi _ (zoneNear hb (P.nearI _ (mem_bondsIn.1 hb).1 hx))

/-- Reality of the first form on every bond. -/
theorem Inputs.joinedFirst_real [NeZero N] (H : P.Inputs B)
    (hv : ∀ x ∈ P.E, B.v x ∈ G.carrier)
    (ho : ∀ b ∈ bondsIn P.O, B.Ao b.1 b.2 ∈ G.lie)
    (hi : ∀ b ∈ bondsIn P.I, B.Ai b.1 b.2 ∈ G.lie)
    (b : Fin 4 × Site C.size) (hb : b ∈ bondsIn P.X) :
    P.joinedFirst B b.1 b.2 ∈ G.lie := by
  rw [joinedFirst]
  split_ifs with hx
  · have h := zoneNear (b := b) hb (P.nearO _ (mem_bondsIn.1 hb).1 (by rw [hx]; norm_num))
    exact twistedFirst_mem_lie (b := b) P.lie (C.spacing_pos 0)
      (Holds.config_real H.outer h (ho b h)) (ho b h) (H.exponentForm_real hv) (H.outerSmall h)
  · exact hi _ (zoneNear hb (P.nearI _ (mem_bondsIn.1 hb).1 hx))

/-- In the remainder the diagonal is never read. -/
theorem second_offDiag (P : ZoneSetup D G) (B : Values N C.size) :
    (P.second B).offDiag =
      twistedSecond (C.spacing 0) P.U (P.exponentForm B) (P.entry B.Wo) B.Fo.offDiag := by
  have hK : (P.second B).offDiag.K =
      (twistedSecond (C.spacing 0) P.U (P.exponentForm B) (P.entry B.Wo) B.Fo.offDiag).K := by
    funext μ ν x
    by_cases h : μ = ν
    · subst ν
      simp [twistedSecond, Ad]
    · simp only [SecondEntryForms.offDiag_K_of_ne _ h, second, twistedSecond]
  refine SecondEntryForms.ext hK rfl ?_
  funext μ x
  have e := (P.second B).Ds2_offDiag (C.spacing 0 : ℂ) P.U
  rw [hK] at e
  exact congrArg (fun f : Form1 N C.size ↦ Ad (zoneTransition (P.exponentForm B) x)
    (P.entry B.Wo μ x) - f μ x - D0 (C.spacing 0 : ℂ) P.U (P.second B).ψ μ x) e.symm

end ZoneSetup

end CoreLean.WilsonLoop
