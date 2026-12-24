module

public import CoreLean.RetainedSupportedCriticalCurrent
public import CoreLean.RetainedCriticalRegularObservation

@[expose] public section

/-! The support contains every observation ball used for a non-prescribed plaquette. -/

namespace CoreLean.RetainedVariational

open Lattices SeqDom SequenceAverages SequenceIndex RetainedGauge LatticePaths Metric
  BlockHolonomies BlockFormDirichlet
open scoped Matrix.Norms.L2Operator

noncomputable section

variable {N : ℕ}
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "Fine[" S "]" => Site (SequenceAverages.N0 S)
local notation "Torus[" S "]" => Tor (ellT (SeqDom.L S) (SeqDom.mT S))

/-- The exterior scale-zero plaquettes of the support are determined by the
same four prescribed rows used in the torus proof. -/
theorem critical_regular_supported_prescribed_plaquette [NeZero N] (S : SeqDom)
    (Z : Set Fine[S]) (U : SupportedConfig S Z N) (V : LBond S → Matˣ) {ε₁ : ℝ}
    (hV : U ∈ SupportedDataFibre S Z V) (hReg : SupportedRegularData S Z V ε₁)
    (i k : Fin 4) (x : Fine[S]) (hik : i ≠ k) (hx : PlaqIn Z i k x)
    (hOutside : ∀ a b, levelPoint S 0 (dataCorner S 0 i k x a b) ∉ S.Ω 1) :
    hs ((plaq (supportedConfigValue S Z U) i k x : Mat) - 1) ≤ ε₁ := by
  classical
  let F := supportedConfigValue S Z U
  have hData : IsDataPlaquette S 0 i k x :=
    ⟨Nat.zero_le _, hik, ⟨false, false, by rw [S.Ω_zero]; trivial⟩, hOutside⟩
  have hCorners (a b : Bool) : dataCorner S 0 i k x a b ∈ Z := by
    cases a <;> cases b <;> simp only [dataCorner, Bool.false_eq_true, ite_false, ite_true, add_zero]
    · exact hx.1
    · exact hx.2.2.1
    · exact hx.2.1
    · exact hx.2.2.2
  refine critical_regular_prescribed_plaquette_of_rows S F V i k x hOutside ?_
    (hReg 0 i k x hData (fun a b => ⟨_, hCorners a b, rfl⟩))
  intro ν z hz hz' hEdge
  have hPlus := RetainedInteriorStraddling.levelPoint_step S (j := 0) (Nat.zero_le S.k) z ν
  change S.ef (z + unit _ ν) = S.ef z + step S 0 ν at hPlus
  have hr : IsLayerBond S (0, S.ef z, ν) :=
    ⟨Nat.zero_le _, S.ef_mem_TL0 z, Or.inl (by rw [S.Ω_zero]; trivial), hz, hPlus ▸ hz'⟩
  let c : LBond S := ⟨_, hr⟩
  have hEnds : z ∈ Z ∧ z + unit _ ν ∈ Z := by
    rcases hEdge with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
    · exact ⟨hx.1, hx.2.1⟩
    · exact ⟨hx.2.2.1, by rw [add_right_comm]; exact hx.2.2.2⟩
    · exact ⟨hx.1, hx.2.2.1⟩
    · exact ⟨hx.2.1, hx.2.2.2⟩
  have hc : c ∈ retainedLayerBonds S (S.ef '' Z) := by
    refine ⟨⟨z, hEnds.1, rfl⟩, ⟨z + unit _ ν, hEnds.2, ?_⟩⟩
    change S.ef (z + unit _ ν) = S.bend 0 (S.ef z) ν
    rw [SFBounds.bend_eq_step, ← hPlus]
  change (if hq : IsLayerBond S (0, S.ef z, ν) then V ⟨_, hq⟩ else 1) = F ν z
  rw [dite_eq_left hr, ← hV c hc, layerData_scale_zero F c rfl]
  change F ν (crd S 0 (S.ef z)) = F ν z
  rw [crd_zero_emb S z]

/-- At scale one the ball is in the prescribed collar of a plaquette corner.
At higher scales the ball is contained in the first domain itself. -/
theorem critical_regular_observation_ball_in_support (S : SeqDom) (e R : ℕ)
    {W : Set Torus[S]} (hW : RetainedSupportWideCollar S e R W) {D : ℝ}
    (hRadius : D + 3 ≤ (R : ℝ) * (S.L : ℝ)^e)
    {p : Set Torus[S]} (hTouch : ∃ x ∈ p, x ∈ S.Ω 1)
    {t : ℕ} (ht : 1 ≤ t) (z : Torus[S])
    (hp : p ⊆ closedBall z (sp S.L S.k t))
    (hBall : closedBall z ((D + 2) * sp S.L S.k t) ⊆ S.Ω (t - 1) \ S.Ω (t + 1)) :
    closedBall z ((D + 2) * sp S.L S.k t) ⊆ W := by
  intro q hq
  by_contra hqOut
  by_cases ht₁ : t = 1
  · subst t
    obtain ⟨x, hx, hx₁⟩ := hTouch
    have hqx := dist_triangle q z x
    have hqZ := Metric.mem_closedBall.mp hq
    have hxZ := Metric.mem_closedBall.mp (hp hx)
    rw [dist_comm z x] at hqx
    have hle : dist q x ≤ (D + 3) * sp S.L S.k 1 := by nlinarith only [hqx, hqZ, hxZ]
    exact (hW q hqOut x hx₁).not_ge
      (hle.trans (mul_le_mul_of_nonneg_right hRadius (Lattices.sp_pos S.Lpos _).le))
  · have hq₁ : q ∈ S.Ω 1 := S.Ω_anti (by omega : 1 ≤ t - 1) (hBall hq).1
    have h := hW q hqOut q hq₁
    rw [dist_self] at h
    exact h.not_ge (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _))
      (Lattices.sp_pos S.Lpos 1).le)

/-- A supported plaquette follows either from its prescribed rows or from
the local estimate in an observation ball contained in the support. -/
theorem critical_regular_local_plaquettes_from_observations (S : SeqDom)
    {W : Set Torus[S]} (U : Config N (SequenceAverages.N0 S)) {ε₁ D c : ℝ}
    (hExterior : ∀ i k x, i ≠ k → PlaqIn (S.ef ⁻¹' W) i k x →
      (∀ a b, levelPoint S 0 (dataCorner S 0 i k x a b) ∉ S.Ω 1) →
      hs ((plaq U i k x : Mat) - 1) ≤ ε₁)
    (hD : 0 ≤ D) (hc : 0 ≤ c) (hε₁ : ε₁ ≤ c)
    (hRM : ((S.L : ℝ) + 1) * (D + 5) ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (hLocal : ∀ i k x, i ≠ k → ∀ m,
      let p := Set.range fun a : Bool × Bool => levelPoint S 0 (dataCorner S 0 i k x a.1 a.2)
      (∃ z ∈ p, z ∈ S.Ω 1) → CriticalRegularObservationAt S D p m →
      hs ((plaq U i k x : Mat) - 1) ≤
        c * (a0 S / sp S.L S.k m)^2) :
    ∀ j ≤ S.k, PlaqBoundHS U
      ((S.ef ⁻¹' W) ∩ S.toDomSeq.Ω j) (c * (a0 S / sp S.L S.k j)^2) := by
  intro j hj i k x hx
  by_cases hik : i = k
  · subst k
    rw [plaq_self, Units.val_one, sub_self, CoreLean.SupportCont.hs_zero]
    exact mul_nonneg hc (sq_nonneg _)
  have hZ : PlaqIn (S.ef ⁻¹' W) i k x := ⟨hx.1.1, hx.2.1.1, hx.2.2.1.1, hx.2.2.2.1⟩
  have hCorner (a b : Bool) : levelPoint S 0 (dataCorner S 0 i k x a b) ∈ S.Ω j := by
    change S.ef (dataCorner S 0 i k x a b) ∈ S.Ω j
    cases a <;> cases b <;> simp only [dataCorner, Bool.false_eq_true, ite_false, ite_true, add_zero]
    · exact S.mem_toDomSeq_Ω.mp hx.1.2
    · exact S.mem_toDomSeq_Ω.mp hx.2.2.1.2
    · exact S.mem_toDomSeq_Ω.mp hx.2.1.2
    · exact S.mem_toDomSeq_Ω.mp hx.2.2.2.2
  by_cases hOut : ∀ a b, levelPoint S 0 (dataCorner S 0 i k x a b) ∉ S.Ω 1
  · have hBound := hExterior i k x hik hZ hOut
    have hj₀ : j = 0 := by
      by_contra hj₀
      exact hOut false false (S.Ω_anti (by omega : 1 ≤ j) (hCorner _ _))
    simpa only [hj₀, show sp S.L S.k 0 = a0 S by simp [sp, a0], div_self (a0_pos S).ne',
      one_pow, mul_one] using hBound.trans hε₁
  push Not at hOut
  obtain ⟨a, b, hab⟩ := hOut
  rcases critical_regular_plaquette_geometry_or_exterior S hD hRM i k x hik with hOut | ⟨m, hObs⟩
  · exact (hOut a b hab).elim
  have hjm : j ≤ m := hObs.2.2.1 j hj (by rintro _ ⟨⟨a, b⟩, rfl⟩; exact hCorner a b)
  have hR := div_le_div_of_nonneg_left (a0_pos S).le (Lattices.sp_pos S.Lpos j) (S.sp_mono hjm)
  exact (hLocal i k x hik m ⟨_, ⟨(a, b), rfl⟩, hab⟩ hObs).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (div_nonneg (a0_pos S).le (Lattices.sp_pos S.Lpos m).le) hR _) hc)



end

end CoreLean.RetainedVariational