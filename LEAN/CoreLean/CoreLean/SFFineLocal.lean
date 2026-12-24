/-
The operator `G'` of the fine model (`Gp'`, the compressed inverse of `DeltaS` with the transports `W_𝐔`) is local and
gauge covariant (BALABAN_CORE.tex, `thm:small-field`(iii) and the locality in `lem:cube-small-field`(iii), in the form
used by the walks).

* `DeltaP_local_piD`, `DeltaS_local_piD`: the values of `Δ'_𝖺` at the sites of `Ω_D` depend on the configuration only
  on the bonds based within the distance `1` of `Ω_D`, once the averages agree (`Ds1D0_local`, `constraintOp0_local`,
  `DeltaP_eq`);
* `Gp'_local`, `ckern_local`: hence `G'` and the compressed kernel;
* `cinv_conj`: the compressed inverse of a conjugate is the conjugate of the compressed inverse;
* `Gp'_gauge`: `G'(𝐔^u) = Ad_uG'(𝐔)Ad_u⁻¹` where `Δ'_𝖺` is covariant (`DeltaS_gauge_comm`, `piD_AdL0`).
-/
module

public import CoreLean.SFFineKernel
public import CoreLean.SFLocalityOps

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open Lattices SequenceOperators CompressedInverse SmallFieldDecay

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable [NeZero N] {S : SeqDom}
/-- **The values of `Δ'_𝖺` at the sites of `Ω_D` are local** (concrete layer, the indicator without the
projection). -/
theorem DeltaP_local_piD {ΩD : Set (Site (SequenceAverages.N0 S))} {U U' : Config N (SequenceAverages.N0 S)}
    (hUU : ∀ μ x, x ∈ nearD S ΩD → U μ x = U' μ x)
    (hQp : Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U = Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U')
    (aa : ℝ) :
    piD ΩD * DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) U aa =
      piD ΩD * DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) U' aa := by
  refine LinearMap.ext fun f => ?_
  have e : ∀ W : Config N (SequenceAverages.N0 S), DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) W aa f =
      Ds1 ((SequenceAverages.a0 S : ℝ) : ℂ) W (D0 ((SequenceAverages.a0 S : ℝ) : ℂ) W f) +
        constraintOp0 S (fun _ => True) (fun W => LogM (W : Mat)) W aa f := fun W => rfl
  show piD ΩD (DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) U aa f) =
    piD ΩD (DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) U' aa f)
  funext x
  rw [piD_apply, piD_apply]
  split_ifs with hx
  · rw [e U, e U', constraintOp0_local hQp, Pi.add_apply, Pi.add_apply, Ds1D0_local hUU _ f hx]
  · rfl

/-- **The values of `Δ'_𝖺` of the fine model at the sites of `Ω_D` are local.** -/
theorem DeltaS_local_piD {ΩD : Set (Site (SequenceAverages.N0 S))} {U U' : Config N (SequenceAverages.N0 S)}
    (hUU : ∀ μ x, x ∈ nearD S ΩD → U μ x = U' μ x)
    (hQp : Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U = Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U') :
    piD ΩD * DeltaS S.toDomSeq U (Wf S U) = piD ΩD * DeltaS S.toDomSeq U' (Wf S U') := by
  set a : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
  have ha : a ^ 2 ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne')
  have e : ∀ V : Config N (SequenceAverages.N0 S), DeltaS S.toDomSeq V (Wf S V) =
      a ^ 2 • SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) V 1 := fun V => by
    rw [SFBounds.DeltaP_eq S V, smul_smul, mul_inv_cancel₀ ha, one_smul]
  rw [e U, e U', mul_smul_comm, mul_smul_comm, DeltaP_local_piD hUU hQp 1]

/-- **`G'` of the fine model is local.** -/
theorem Gp'_local {ΩD : Set (Site (SequenceAverages.N0 S))} {U U' : Config N (SequenceAverages.N0 S)}
    (hUU : ∀ μ x, x ∈ nearD S ΩD → U μ x = U' μ x)
    (hQp : Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U = Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U') :
    Gp' S.toDomSeq U (Wf S U) ΩD = Gp' S.toDomSeq U' (Wf S U') ΩD :=
  cinv_congr (DeltaS_local_piD hUU hQp)

/-- **The compressed kernel of the fine model is local.** -/
theorem ckern_local {ΩD : Set (Site (SequenceAverages.N0 S))} {U U' : Config N (SequenceAverages.N0 S)}
    (hUU : ∀ μ x, x ∈ nearD S ΩD → U μ x = U' μ x)
    (hQp : Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U = Qpseq S (fun _ => True) (fun W => LogM (W : Mat)) U') :
    ckern (piD ΩD) (DeltaS S.toDomSeq U (Wf S U)) = ckern (piD ΩD) (DeltaS S.toDomSeq U' (Wf S U')) := by
  unfold ckern; rw [DeltaS_local_piD hUU hQp]

/-- **The compressed inverse of a conjugate** is the conjugate of the compressed inverse. -/
lemma cinv_conj {V : Type*} [AddCommGroup V] [Module ℂ V] {P T T' A B : Module.End ℂ V}
    (hAB : A * B = 1) (hBA : B * A = 1) (hPA : P * A = A * P) (hT : T' * A = A * T) :
    cinv P T' = A * cinv P T * B := by
  have hPB : P * B = B * P := by
    calc P * B = B * A * P * B := by rw [hBA, one_mul]
      _ = B * (P * A) * B := by rw [hPA]; simp only [mul_assoc]
      _ = B * P := by rw [mul_assoc, mul_assoc, hAB, mul_one]
  have hT' : T' = A * T * B := by
    calc T' = T' * A * B := by rw [mul_assoc, hAB, mul_one]
      _ = A * T * B := by rw [hT]
  have hK : ckern P T' = A * ckern P T * B := by
    unfold ckern
    rw [hT']
    calc P * (A * T * B) * P + (1 - P) = A * (P * T * P) * B + A * (1 - P) * B := by
          congr 1
          · calc P * (A * T * B) * P = (P * A) * T * (B * P) := by simp only [mul_assoc]
              _ = (A * P) * T * (P * B) := by rw [hPA, hPB]
              _ = A * (P * T * P) * B := by simp only [mul_assoc]
          · rw [mul_sub, sub_mul, mul_one, hAB, mul_assoc, hPB, ← mul_assoc, hAB, one_mul]
      _ = A * (P * T * P + (1 - P)) * B := by rw [mul_add, add_mul]
  let a : (Module.End ℂ V)ˣ := ⟨A, B, hAB, hBA⟩
  have hinv : Ring.inverse (A * ckern P T * B) = A * Ring.inverse (ckern P T) * B := by
    by_cases hu : IsUnit (ckern P T)
    · obtain ⟨k, hk⟩ := hu
      have e : A * ckern P T * B = ((a * k * a⁻¹ : (Module.End ℂ V)ˣ) : Module.End ℂ V) := by
        rw [← hk]; rfl
      rw [e, Ring.inverse_unit, ← hk, Ring.inverse_unit]
      rfl
    · have hu' : ¬ IsUnit (A * ckern P T * B) := by
        intro h
        apply hu
        have e : ckern P T = B * (A * ckern P T * B) * A := by
          rw [show B * (A * ckern P T * B) * A = (B * A) * ckern P T * (B * A) by simp only [mul_assoc],
            hBA, one_mul, mul_one]
        rw [e]
        exact ((a⁻¹).isUnit.mul h).mul a.isUnit
      rw [Ring.inverse_non_unit _ hu, Ring.inverse_non_unit _ hu', mul_zero, zero_mul]
  unfold cinv
  rw [hK, hinv]
  calc P * (A * Ring.inverse (ckern P T) * B) = (P * A) * Ring.inverse (ckern P T) * B := by simp only [mul_assoc]
    _ = A * (P * Ring.inverse (ckern P T)) * B := by rw [hPA]; simp only [mul_assoc]

/-- **`G'` of the fine model is gauge covariant** where `Δ'_𝖺` of the concrete layer is. -/
theorem Gp'_gauge (U U' : Config N (SequenceAverages.N0 S)) (u : Site (SequenceAverages.N0 S) → GLN)
    (ΩD : Set (Site (SequenceAverages.N0 S)))
    (h : SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) U' 1 * SFCov.AdL0 S u =
      SFCov.AdL0 S u * SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Mat)) U 1) :
    Gp' S.toDomSeq U' (Wf S U') ΩD =
      SFCov.AdL0 S u * Gp' S.toDomSeq U (Wf S U) ΩD * SFCov.AdL0 S (fun x => (u x)⁻¹) :=
  cinv_conj (SFCov.AdL0_mul_inv S u) (SFCov.AdL0_inv_mul S u) (piD_AdL0 S ΩD u) (DeltaS_gauge_comm S U U' u h)

end SFBounds
end CoreLean

end
