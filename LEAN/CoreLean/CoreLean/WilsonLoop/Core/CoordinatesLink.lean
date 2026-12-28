module

public import CoreLean.WilsonLoop.Core.JacobianLink
public import CoreLean.WilsonLoop.Core.UnitAverageLocality

@[expose] public section

/-!
# The coordinates of a step and a coordinate setting of the sequence

Core (`BALABAN_CORE.tex`) `thm:fluctuation-coordinates`, `def:fluctuation-remainder`: a coordinate setting `σ` of a sequence of domains is *linked* to
the sets `𝖼'`, `𝖻'` and a reference field `V` of the unit lattice (`IsCoordinateLink`), if it has the same coarse bonds, its fine bonds contain `𝖻'`, and
the reference fields agree on the two blocks of every coarse bond. Then the projection `C`, the field `B'`, and the logarithm of the Jacobian agree.

* `IsCoordinateLink.cast_Cmap`: `C B̃`.
* `IsCoordinateLink.cast_Bprime`: `B'(B̃)`.
* `IsCoordinateLink.exists_log_fluctJacobian_div_eq`: `log(𝒥(V, B̃)/𝒥(V, 0)) = Σ_c J_c(C B̃) + Σ_b log det φ(ad_{B'(b)})`.
-/

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open WilsonLoop GaugeGroup Lattices SequenceIndex SequenceAverages MultiscaleAverages BlockPaths AverageHolo RelativeAverage

namespace WilsonLoop

/-- The factor `det(I - (L q_c)⁻¹K_c)` reads the reference field on the two blocks of `c`. -/
theorem inverse_unitQc_comp_unitCentralDeriv_congr_config {r : ℝ} {L m : ℕ} [NeZero (L * m)] (hL : Odd L) (hm : 2 ≤ m) {V V' : Config N (L * m)}
    {c : Fin 4 × Site m} (h : ∀ σ w, blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ σ) → V σ w = V' σ w) (B : Form1 N (L * m)) :
    Ring.inverse ((L : ℂ) • unitQc r L V c) ∘L unitCentralDeriv r L V B c =
      Ring.inverse ((L : ℂ) • unitQc r L V' c) ∘L unitCentralDeriv r L V' B c := by
  rw [unitQc_congr_config hL hm h, unitCentralDeriv, unitCentralDeriv,
    show (fun B ↦ unitD r L V B c.1 c.2) = fun B ↦ unitD r L V' B c.1 c.2 from funext (unitD_apply_congr_config hL hm h)]

end WilsonLoop

namespace RetainedUnit

/-- The central bond commutes with the identification of the lattices. -/
theorem cast_bZero {n n' : ℕ} (e : n = n') (y : Site n) (μ : Fin 4) (h : ℕ) :
    ((bZero y μ h).1, (bZero y μ h).2.cast e) = bZero (y.cast e) μ h := by
  subst e
  rfl

variable {S : SeqDom} {n : ℕ} {G : GaugeGroup N} {r : ℝ}

/-- **A coordinate setting linked to the sets and the reference field of the unit lattice** (Core, `def:coordinate-setting`, `def:step-setting`): the
same coarse bonds, fine bonds which contain `𝖻'`, and the same reference field on the two blocks of every coarse bond. -/
structure IsCoordinateLink {L m : ℕ} [NeZero (L * m)] (e : m = nn (hS S) S.mT S.k (n + 1)) (h : nn (hS S) S.mT S.k n = L * m)
    (σ : CoordSetting G (r0 (hS S) (avgHoloRadius r S.L)) (hS S) S.mT S.k n) (T : CoordinateSets L m) (V : Config N (L * m)) : Prop where
  /-- The coarse bonds agree. -/
  mem_cset (c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1))) : c ∈ σ.cset ↔ (c.1, c.2.cast e.symm) ∈ T.coarse
  /-- The fine bonds of the setting contain `𝖻'`. -/
  mem_bset (b : Fin 4 × Site (nn (hS S) S.mT S.k n)) : (b.1, b.2.cast h) ∈ T.fine → b ∈ σ.bset
  /-- The reference fields agree on the blocks of the coarse bonds. -/
  Vref (c : Fin 4 × Site m) (_ : c ∈ T.coarse) (τ : Fin 4) (w : Site (L * m)) :
    blockPair L c.1 c.2 w → blockPair L c.1 c.2 (w + unit _ τ) → σ.Vref.cast h τ w = V τ w

namespace IsCoordinateLink

variable {σ : CoordSetting G (r0 (hS S) (avgHoloRadius r S.L)) (hS S) S.mT S.k n}

section Link

variable {L m : ℕ} [NeZero (L * m)] {e : m = nn (hS S) S.mT S.k (n + 1)} {h : nn (hS S) S.mT S.k n = L * m} {T : CoordinateSets L m}
  {V : Config N (L * m)}

/-- **The projections `C` agree** (Core, `def:unit-average`(iii)). -/
theorem cast_Cmap (H : IsCoordinateLink e h σ T V) (eL : L = S.L) (hr : G.IsLogRadius r) (hG : G.LieInput) (hn : n < S.k) (B : T.starBonds → LieSpace hG) :
    Form1.cast h (σ.Cmap (Form1.cast h.symm (lieForm hG T.starBonds B))) = unitProj r L V T.coarse (lieForm hG T.starBonds B) := by
  subst eL e
  have hcs : σ.cset = T.coarse := Finset.ext fun c ↦ by simpa using H.mem_cset c
  have h2 := two_le_nn (hS S) S.mT S.k (n + 1)
  have hloops : ∀ c ∈ σ.cset, (σ.Vref.cast (S.nn_eq_L_mul hn)).AvgLoopsLtAt r S.L c.1 c.2 := fun c hc ↦ by
    obtain ⟨u, A, H'⟩ := σ.exists_isNearTrivialWith hn hc
    exact H'.avgLoopsLtAt hr S.L_odd h2 (unitNearRadius_le_unitRadius hr.pos S.L_odd.pos)
  have hstar : σ.restrictStar (Form1.cast h.symm (lieForm hG T.starBonds B)) = Form1.cast h.symm (lieForm hG T.starBonds B) := by
    refine σ.restrictStar_eq_self fun b hb ↦ ?_
    rw [Form1.cast_apply_eq]
    refine lieForm_apply_of_notMem _ fun hb' ↦ hb ⟨H.mem_bset b (T.starBonds_subset hb'), ?_⟩
    rintro ⟨c, hc, rfl⟩
    refine (CoordinateSets.mem_starBonds.1 hb').2 c (hcs ▸ hc) ?_
    rw [unitCentralBond_eq_bZero, scaleSite_eq_cast_up hn h, ← hS_eq_div_two]
    exact (cast_bZero h _ _ _).symm
  rw [cast_Cmap_eq_unitProj _ hn σ hloops, hstar, Form1.cast_cast, hcs]
  exact congrArg (· (lieForm hG T.starBonds B)) (unitProj_congr_config S.L_odd h2 H.Vref)

/-- **The fields `B'(B̃)` agree** (Core, `eq:fluctuation-coordinates`), for `‖C B̃‖ ≤ a₇`. -/
theorem cast_Bprime (H : IsCoordinateLink e h σ T V) (eL : L = S.L) (hr : G.IsLogRadius r) (hG : G.LieInput) (hn : n < S.k)
    {B : T.starBonds → LieSpace hG} (hB : ‖unitProj r L V T.coarse (lieForm hG T.starBonds B)‖ ≤ unitFixedRadius r L) :
    Form1.cast h (Bprime σ (Form1.cast h.symm (lieForm hG T.starBonds B))) = linearisedForm hG r L T V B := by
  have hC := H.cast_Cmap eL hr hG hn B
  subst eL e
  have hcs : σ.cset = T.coarse := Finset.ext fun c ↦ by simpa using H.mem_cset c
  have h2 := two_le_nn (hS S) S.mT S.k (n + 1)
  rw [← hC, Form1.norm_cast] at hB
  rw [linearisedForm, ← hC, σ.cast_Bprime_eq hr hn hB, hcs, unitLinearising, unitLinearising, unitH_congr_config S.L_odd h2 H.Vref]
  exact congrArg (_ - ·) (unitH_congr fun c hc ↦ unitD_apply_congr_config S.L_odd h2 (H.Vref c hc) _)

end Link

/-- **The logarithm of the Jacobian of the coordinates** (Core, `eq:jacobian`, `eq:fluctuation-remainder`): for a linked setting, `‖C B̃‖ ≤ a₇/2`, and
small `B'(B̃)`, `log(𝒥(V, B̃)/𝒥(V, 0)) = Σ_c J_c(C B̃) + Σ_b log det φ(ad_{B'(B̃)(b)})`. -/
theorem exists_log_fluctJacobian_div_eq [CompactSpace G.carrier] [NeZero N] (hr : G.IsLogRadius r) (hG : G.LieInput) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ {S : SeqDom} {n : ℕ} {σ : CoordSetting G (r0 (hS S) (avgHoloRadius r S.L)) (hS S) S.mT S.k n}
      {L m : ℕ} [NeZero (L * m)] {e : m = nn (hS S) S.mT S.k (n + 1)} {h : nn (hS S) S.mT S.k n = L * m} {T : CoordinateSets L m}
      {F V : GField G (L * m)} (_ : IsCoordinateLink e h σ T V.toConfig) (_ : L = S.L) (_ : n < S.k) (_ : 3 ≤ m)
      (_ : IsCoordinateSetting G r T F.toConfig V.toConfig) (_ : GField.glue T.fine (GField.restrict T.fine V) F = V)
      (B : T.starBonds → LieSpace hG) (_ : ‖unitProj r L V.toConfig T.coarse (lieForm hG T.starBonds B)‖ ≤ unitFixedRadius r L / 2)
      (_ : ‖linearisedForm hG r L T V.toConfig B‖ < ρ),
      ((Real.log (fluctJacobian hG r L T V.toConfig B / fluctJacobian hG r L T V.toConfig 0) : ℝ) : ℂ) =
        ∑ c ∈ σ.cset, Jc σ hG (σ.Cmap (Form1.cast h.symm (lieForm hG T.starBonds B))) c +
          ∑ b ∈ σ.bset, Complex.log (detC hG (Bprime σ (Form1.cast h.symm (lieForm hG T.starBonds B)) b.1 b.2)) := by
  obtain ⟨ρ, hρ, hJ⟩ := exists_log_fluctJacobian_div hr hG
  refine ⟨ρ, hρ, ?_⟩
  intro S n σ L m _ e h T F V H eL hn hm hset hV B hB hb
  have hpos := unitFixedRadius_pos hr.pos (eL ▸ S.L_odd.pos : 0 < L)
  have hB1 := hB.trans (half_le_self hpos.le)
  have hC := H.cast_Cmap eL hr hG hn B
  have hB' := H.cast_Bprime eL hr hG hn hB1
  subst eL e
  have hR := IsRealCoordinateSetting.of_gField hset
  have h2 := two_le_nn (hS S) S.mT S.k (n + 1)
  have hcs : σ.cset = T.coarse := Finset.ext fun c ↦ by simpa using H.mem_cset c
  have hval : ∀ b : T.fine, LieSpace.val (linearisedField hG r S.L T V.toConfig B b) = linearisedForm hG r S.L T V.toConfig B b.1.1 b.1.2 :=
    fun b ↦ by rw [← hR.lieForm_linearisedField hr S.L_odd h2 hB1, lieForm_apply_of_mem _ b.2]
  rw [hJ S.L_odd hm hset hV B hB fun b ↦ by
    rw [hval b]
    exact ((norm_le_pi_norm _ _).trans (norm_le_pi_norm (linearisedForm hG r S.L T V.toConfig B) _)).trans_lt hb]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [hcs]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hlie := (hR.isRealUnitAverage hG hr S.L_odd h2).unitProj_apply_mem_lie hG (lieForm_apply_mem (hG := hG) B)
    have hT := hR.mapsTo_inverse_unitQc_unitCentralDeriv_lie hr S.L_odd hG h2 (hB.trans_lt (half_lt_self hpos)) hlie hc
    have hcong := inverse_unitQc_comp_unitCentralDeriv_congr_config (r := r) S.L_odd h2 (H.Vref c hc)
      (unitProj r S.L V.toConfig T.coarse (lieForm hG T.starBonds B))
    rw [← hcong, ← hC] at hT
    rw [← σ.log_centralLinearisingDet_eq hr hG hn (hcs ▸ hc) (by
      rw [← Form1.norm_cast h, hC]
      exact hB.trans_lt (half_lt_self hpos)) hT, centralLinearisingDet, centralLinearisingDet, ← hcong, hC]
  · have hφ : Function.Injective fun b : Fin 4 × Site (nn (hS S) S.mT S.k n) ↦ (b.1, b.2.cast h) := fun b b' hbb ↦
      Prod.ext (Prod.ext_iff.1 hbb).1 (Site.cast_injective h (Prod.ext_iff.1 hbb).2)
    have h1 : ∀ b : Fin 4 × Site (nn (hS S) S.mT S.k n), Bprime σ (Form1.cast h.symm (lieForm hG T.starBonds B)) b.1 b.2 =
        linearisedForm hG r S.L T V.toConfig B b.1 (b.2.cast h) := fun b ↦ by
      rw [← hB', Form1.cast_apply_cast]
    set f : Fin 4 × Site (S.L * nn (hS S) S.mT S.k (n + 1)) → ℂ := fun b ↦
      Complex.log (detC hG (linearisedForm hG r S.L T V.toConfig B b.1 b.2)) with hf
    refine (Finset.sum_congr rfl fun b _ ↦ by rw [hval b]).trans ((Finset.sum_coe_sort T.fine f).trans
      (Eq.trans ?_ ((Finset.sum_image (f := f) hφ.injOn).trans (Finset.sum_congr rfl fun b _ ↦ by rw [hf, h1 b]))))
    refine Finset.sum_subset (fun b hb' ↦ Finset.mem_image.2 ⟨(b.1, b.2.cast h.symm), H.mem_bset _ ?_, ?_⟩) fun b _ hb' ↦ ?_
    · simpa using hb'
    · simp
    · rw [hf]
      simp only []
      rw [linearisedForm_apply_of_notMem_fine _ _ hb', detC_zero, Complex.log_one]

end IsCoordinateLink

end RetainedUnit

end CoreLean
