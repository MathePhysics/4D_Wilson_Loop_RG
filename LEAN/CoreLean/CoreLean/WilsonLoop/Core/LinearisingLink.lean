module

public import CoreLean.RetainedFluctuationCoordinates
public import CoreLean.WilsonLoop.Core.FluctuationCoordinates
public import CoreLean.WilsonLoop.Core.StepMoveField
public import CoreLean.WilsonLoop.Core.UnitCovarianceBridge

@[expose] public section

/-!
# The coordinates of the fluctuation in the two layers

Core (`BALABAN_CORE.tex`) `eq:fluctuation-coordinates`: the form `B'(B̃) = C B̃ - h D̃(C B̃)` of a coordinate setting of a sequence (`Bprime`), transported
to the unit lattice of `T^{(n+1)}`, is the linearising transformation of `C B̃` (`unitLinearising`), for a setting with the radius `r₀(r_G/(16L))`.

* `CoordSetting.exists_isNearTrivialWith`: the hypothesis of `lem:unit-average-bond` at the coarse bonds.
* `CoordSetting.Dset_eq_unitD`: the fixed points `D̃` agree.
* `CoordSetting.cast_Bprime_eq`: the forms agree.
-/

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open Lattices SequenceIndex SequenceAverages MultiscaleAverages BlockPaths AverageHolo

namespace RetainedUnit

open WilsonLoop

/-- The fixed point `D̃(B)(c)` commutes with the identification of the lattices. -/
theorem Dt_cast {n n' : ℕ} (e : n = n') (V : Config N n) (y : Site n) (μ : Fin 4) (h : ℕ) (a : ℝ) (B : Form1 N n) :
    Dt (V.cast e) (y.cast e) μ h a (Form1.cast e B) = Dt V y μ h a B := by
  subst e
  rfl

/-- The map `q_c` commutes with the identification of the lattices. -/
theorem qc_cast {n n' : ℕ} (e : n = n') (V : Config N n) (y : Site n) (μ : Fin 4) (h : ℕ) :
    qc (V.cast e) (y.cast e) μ h = qc V y μ h := by
  subst e
  rfl

variable {S : SeqDom} {n : ℕ} {G : GaugeGroup N} {r : ℝ}

namespace CoordSetting

variable (σ : CoordSetting G (r0 (hS S) (avgHoloRadius r S.L)) (hS S) S.mT S.k n)

/-- **The hypothesis of `lem:unit-average-bond`** holds at the coarse bonds of a setting, on the unit lattice. -/
theorem exists_isNearTrivialWith (hn : n < S.k) {c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1))} (hc : c ∈ σ.cset) :
    ∃ u A, IsNearTrivialWith S.L G (σ.Vref.cast (S.nn_eq_L_mul hn)) c (unitNearRadius r S.L) u A := by
  have hh : 1 ≤ hS S := by have := S.three_le_L; have := L_eq S; omega
  have H := (coordBondHyp σ hh S.one_le_mT hn hc).cast (S.nn_eq_L_mul hn)
  rw [cm, ← scaleSite_eq_cast_up hn] at H
  have key : ∀ {h : ℕ}, h = S.L / 2 → ∀ {u A},
      BondHyp G h (avgHoloRadius r S.L) (scaleSite S.L c.2) c.1 (σ.Vref.cast (S.nn_eq_L_mul hn)) u A →
        BondHyp G (S.L / 2) (avgHoloRadius r S.L) (scaleSite S.L c.2) c.1 (σ.Vref.cast (S.nn_eq_L_mul hn)) u A := by
    rintro _ rfl _ _ H
    exact H
  exact ⟨_, _, (key (hS_eq_div_two S) H).isNearTrivialWith S.L_odd⟩

/-- The number `a₇` of the setting. -/
theorem a7_eq (S : SeqDom) (r : ℝ) : a7 (hS S) (avgHoloRadius r S.L) = unitFixedRadius r S.L := by
  rw [hS_eq_div_two]
  exact a7_avgHoloRadius S.L_odd

/-- **The fixed points `D̃` of the two layers agree** at the coarse bonds, for `‖B‖ ≤ a₇`. -/
theorem Dset_eq_unitD (hr : G.IsLogRadius r) (hn : n < S.k) {c : Fin 4 × Site (nn (hS S) S.mT S.k (n + 1))} (hc : c ∈ σ.cset)
    {B : Form1 N (nn (hS S) S.mT S.k n)} (hB : ‖B‖ ≤ unitFixedRadius r S.L) :
    Dset σ (a7 (hS S) (avgHoloRadius r S.L)) B c =
      unitD r S.L (σ.Vref.cast (S.nn_eq_L_mul hn)) (Form1.cast (S.nn_eq_L_mul hn) B) c.1 c.2 := by
  obtain ⟨u, A, H⟩ := σ.exists_isNearTrivialWith hn hc
  have h2 : 2 ≤ nn (hS S) S.mT S.k (n + 1) := two_le_nn (hS S) S.mT S.k (n + 1)
  rw [Dset_of_mem σ hc, H.unitD_apply_eq_Dt hr S.L_odd h2 ((blockNorm_le_norm c _).trans ((Form1.norm_cast _ B).trans_le hB)),
    scaleSite_eq_cast_up hn (S.nn_eq_L_mul hn), ← hS_eq_div_two, Dt_cast, a7_eq S r]

/-- **The coordinates of the two layers agree** (Core, `eq:fluctuation-coordinates`): `B'(B̃)` on the unit lattice, for `‖C B̃‖ ≤ a₇`. -/
theorem cast_Bprime_eq (hr : G.IsLogRadius r) (hn : n < S.k) {B : Form1 N (nn (hS S) S.mT S.k n)}
    (hB : ‖σ.Cmap B‖ ≤ unitFixedRadius r S.L) :
    Form1.cast (S.nn_eq_L_mul hn) (Bprime σ B) =
      unitLinearising r S.L (σ.Vref.cast (S.nn_eq_L_mul hn)) σ.cset (Form1.cast (S.nn_eq_L_mul hn) (σ.Cmap B)) := by
  have hV : ∀ c ∈ σ.cset, (σ.Vref.cast (S.nn_eq_L_mul hn)).AvgLoopsLtAt r S.L c.1 c.2 := fun c hc => by
    obtain ⟨u, A, H⟩ := σ.exists_isNearTrivialWith hn hc
    exact H.avgLoopsLtAt hr S.L_odd (two_le_nn (hS S) S.mT S.k (n + 1)) (unitNearRadius_le_unitRadius hr.pos S.L_odd.pos)
  rw [Bprime, ← Form1.castₗ_apply, map_sub, Form1.castₗ_apply, Form1.castₗ_apply, cast_hmap_eq_unitH _ hn σ hV, unitLinearising]
  refine congrArg (_ - ·) (unitH_congr fun c hc => ?_)
  exact σ.Dset_eq_unitD hr hn hc hB

end CoordSetting

end RetainedUnit

end CoreLean

end
