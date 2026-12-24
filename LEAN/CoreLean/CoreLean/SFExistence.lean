/-
`thm:small-field`(i) at the concrete operators on the torus (`𝐔 = e^{iX}`, `𝖺 = 1`): the existence (the compressed
kernels of `Δ'_𝖺` and `Δ_𝖺` are invertible, so that `G'` and `G` are their compressed inverses) and the symmetry of
`G'` for the pairing `⟨f, g⟩ = a₀⁴Σ_x tr(f(x)g(x))` (`pairForm0`).

* `ckern_smul_isUnit`, `ckern_mulproj_isUnit`: the invertibility of `ckern` under scalars and a commuting projection;
* `Gp_exists`, `Gs_exists`; `Gp_symm`.
-/
module

public import CoreLean.SFHolder

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open CompressedInverse

section Kernels

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- `ckern P (cT) = (cP + 1 - P)·ckern P T` is invertible with `ckern P T`, for an idempotent `P` and `c ≠ 0`. -/
lemma ckern_smul_isUnit (P T : Module.End ℂ V) (hP : ∀ x, P (P x) = P x) {c : ℂ} (hc : c ≠ 0)
    (hK : IsUnit (ckern P T)) : IsUnit (ckern P (c • T)) := by
  have e : ckern P (c • T) = (c • P + (1 - P)) * ckern P T := by
    refine LinearMap.ext fun x => ?_
    simp only [ckern_apply, Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
      Module.End.one_apply, map_add, map_sub, map_smul, hP]
    abel
  have hu : IsUnit (c • P + (1 - P)) := by
    refine ⟨⟨c • P + (1 - P), c⁻¹ • P + (1 - P), ?_, ?_⟩, rfl⟩ <;>
    · refine LinearMap.ext fun x => ?_
      simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sub_apply,
        Module.End.one_apply, map_add, map_sub, map_smul, hP]
      simp only [sub_self, add_zero, smul_smul, inv_mul_cancel₀ hc, mul_inv_cancel₀ hc, one_smul]
      abel
  rw [e]; exact hu.mul hK

/-- `ckern (πP) T = π ckern P T + (1 - π)` is invertible with `ckern P T`, for an idempotent `π` commuting with `P`
and `T`. -/
lemma ckern_mulproj_isUnit (π P T : Module.End ℂ V) (hπ : ∀ x, π (π x) = π x)
    (hπP : ∀ x, π (P x) = P (π x)) (hπT : ∀ x, π (T x) = T (π x)) (hK : IsUnit (ckern P T)) :
    IsUnit (ckern (π * P) T) := by
  set K := ckern P T
  have hπK : ∀ v, π (K v) = K (π v) := fun v => by
    simp only [K, ckern_apply, map_add, map_sub, hπP, hπT]
  set Ki := ((hK.unit⁻¹ : (Module.End ℂ V)ˣ) : Module.End ℂ V)
  have hπKi : ∀ v, π (Ki v) = Ki (π v) := fun v => by
    have hc : Commute π Ki := Commute.units_inv_right (by
      rw [hK.unit_spec]; exact LinearMap.ext fun x => by simp only [Module.End.mul_apply, hπK])
    have := congrArg (fun F : Module.End ℂ V => F v) hc.eq
    simpa only [Module.End.mul_apply] using this
  have hKKi : ∀ v, K (Ki v) = v := fun v => by
    have := congrArg (fun F : Module.End ℂ V => F v) hK.mul_val_inv
    simpa only [Module.End.mul_apply, Module.End.one_apply] using this
  have hKiK : ∀ v, Ki (K v) = v := fun v => by
    have := congrArg (fun F : Module.End ℂ V => F v) hK.val_inv_mul
    simpa only [Module.End.mul_apply, Module.End.one_apply] using this
  set E : Module.End ℂ V := π * Ki + (1 - π)
  have hKQ : ckern (π * P) T = π * K + (1 - π) := by
    refine LinearMap.ext fun x => ?_
    simp only [K, ckern_apply, Module.End.mul_apply, LinearMap.add_apply, LinearMap.sub_apply, Module.End.one_apply,
      map_add, map_sub, hπP, hπT, hπ]
    abel
  refine ⟨⟨ckern (π * P) T, E, ?_, ?_⟩, rfl⟩ <;> rw [hKQ] <;>
  · refine LinearMap.ext fun x => ?_
    simp only [E, Module.End.mul_apply, LinearMap.add_apply, LinearMap.sub_apply, Module.End.one_apply, map_add,
      map_sub, hπ, hπK, hπKi, hKKi, hKiK]
    abel

end Kernels

variable (S : Lattices.SeqDom) {N : ℕ}

local notation "NF" => SequenceAverages.N0 S
set_option quotPrecheck false in
local notation "jj" => (S.toDomSeq).sc

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity ConcretePairing

/-- **`thm:small-field`(i), the existence of `G'`**: the compressed kernel of `Δ'_𝖺` at the concrete operator is
invertible (`DeltaP_eq`, `piF0_eq`, and the invertibility of `Δ'(𝐔, W_𝐔)` of the fine model). -/
theorem Gp_exists [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N NF)
    (hcomm : ∀ f, SequenceOperators.piF0 hG Set.univ (DeltaS S.toDomSeq U (Wf S U) f) =
      DeltaS S.toDomSeq U (Wf S U) (SequenceOperators.piF0 hG Set.univ f))
    (hK : IsUnit (ckern (piD Set.univ) (DeltaS S.toDomSeq U (Wf S U)))) :
    IsUnit (ckern (SequenceOperators.piF0 hG Set.univ)
      (SequenceOperators.DeltaP S (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1)) := by
  have ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (SequenceAverages.a0_pos S).ne'
  rw [DeltaP_eq S U]
  set π := SequenceOperators.piF0 hG (Set.univ : Set (Site NF))
  have hπ : ∀ f, π (π f) = π f := fun f => SequenceOperators.piF0_idem hG _ f
  have hD : ∀ f : Site NF → Matrix (Fin N) (Fin N) ℂ, piD (Set.univ : Set (Site NF)) f = f := fun f => by
    funext x; simp [piD_apply]
  have hπP : ∀ f, π (piD Set.univ f) = piD Set.univ (π f) := fun f => by rw [hD, hD]
  have h1 := ckern_mulproj_isUnit π (piD Set.univ) (DeltaS S.toDomSeq U (Wf S U)) hπ hπP hcomm hK
  have hπD : π * piD (Set.univ : Set (Site NF)) = π := LinearMap.ext fun f => by
    simp only [Module.End.mul_apply, hD]
  rw [hπD] at h1
  exact ckern_smul_isUnit π _ hπ (inv_ne_zero (pow_ne_zero 2 ha)) h1

/-- **`thm:small-field`(i), the existence of `G`**: the compressed kernel of `Δ_𝖺` at the concrete operator is
invertible when that of `T(𝐔)` is (`DeltaA_piF1`). -/
theorem Gs_exists [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (X : Fin 4 → Site NF → Matrix (Fin N) (Fin N) ℂ)
    (hUc : ∀ μ x, cfgX X μ x ∈ G.complexified)
    (hW : ∀ y ∈ detB S.toDomSeq, ∀ x ∈ Blk S.toDomSeq (jj y) y, ∀ Z,
      piProj hG (Ad (Wf S (cfgX X) y x) Z) = Ad (Wf S (cfgX X) y x) (piProj hG Z))
    (hK : IsUnit (ckern (piD Set.univ) (DeltaS S.toDomSeq (cfgX X) (Wf S (cfgX X)))))
    (hT : Function.Bijective (kerLin (kerT S (Subtype.val : BD S Set.univ → Site NF) X (Wf S (cfgX X)) Set.univ)))
    (hM : IsUnit (Mc S X (Wf S (cfgX X)))) (ha : ((SequenceAverages.a0 S : ℝ) : ℂ) ≠ 0)
    (hU : IsUnit (ckern (SequenceOperators.piF1 hG Set.univ) (TU S hG X (Wf S (cfgX X)) (QOpc S X)))) :
    IsUnit (ckern (SequenceOperators.piF1 hG Set.univ)
      (SequenceOperators.DeltaA S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
        Set.univ ha)) := by
  have hk : ckern (SequenceOperators.piF1 hG Set.univ)
      (SequenceOperators.DeltaA S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) (cfgX X) 1
        Set.univ ha) =
      ckern (SequenceOperators.piF1 hG Set.univ)
        (((((SequenceAverages.a0 S : ℝ) : ℂ)) ^ 2)⁻¹ • TU S hG X (Wf S (cfgX X)) (QOpc S X)) := by
    refine LinearMap.ext fun x => ?_
    simp only [ckern_apply, LinearMap.smul_apply]
    rw [DeltaA_piF1 S hG X hUc hW hK hT hM ha]
  rw [hk]
  exact ckern_smul_isUnit _ _ (fun x => SequenceOperators.piF1_idem hG _ x) (inv_ne_zero (pow_ne_zero 2 ha)) hU

/-- **`thm:small-field`(i), the symmetry of `G'`** for the pairing `⟨f, g⟩ = a₀⁴Σ_x tr(f(x)g(x))`, on the torus. -/
theorem Gp_symm [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (U : Config N NF)
    (hcomm : ∀ f, SequenceOperators.piF0 hG Set.univ (DeltaS S.toDomSeq U (Wf S U) f) =
      DeltaS S.toDomSeq U (Wf S U) (SequenceOperators.piF0 hG Set.univ f))
    (hK : IsUnit (ckern (piD Set.univ) (DeltaS S.toDomSeq U (Wf S U))))
    (f g : Site NF → Matrix (Fin N) (Fin N) ℂ) :
    SequenceOperators.pairForm0 ((SequenceAverages.a0 S : ℝ) : ℂ)
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1 Set.univ f) g =
      SequenceOperators.pairForm0 ((SequenceAverages.a0 S : ℝ) : ℂ) f
        (SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1 Set.univ g) := by
  set a : ℂ := ((SequenceAverages.a0 S : ℝ) : ℂ)
  set π := SequenceOperators.piF0 hG (Set.univ : Set (Site NF))
  set G' := Gp' S.toDomSeq U (Wf S U) Set.univ
  have hP : ∀ f g : Site NF → Matrix (Fin N) (Fin N) ℂ,
      SequenceOperators.pairForm0 a f g = a ^ 4 * P0 f g := fun f g => by
    simp only [SequenceOperators.pairForm0, P0, wpair_apply, Finset.mul_sum, a1]
    refine Finset.sum_congr rfl fun x _ => ?_
    push_cast; ring
  have hπx : ∀ (h : Site NF → Matrix (Fin N) (Fin N) ℂ) x, π h x = piProj hG (h x) := fun h x => by
    simp [π, SequenceOperators.piF0, Set.indicator_apply]
  have hπs : ∀ f g : Site NF → Matrix (Fin N) (Fin N) ℂ, P0 (π f) g = P0 f (π g) := fun f g => by
    simp only [P0, wpair_apply, hπx, a1]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [ntr_proj_symm hG]
  have hD : ∀ f : Site NF → Matrix (Fin N) (Fin N) ℂ, piD (Set.univ : Set (Site NF)) f = f := fun f => by
    funext x; simp [piD_apply]
  have hπD : ∀ f, π (piD Set.univ f) = piD Set.univ (π f) := fun f => by rw [hD, hD]
  have hπG : ∀ f, π (G' f) = G' (π f) := fun f => commute_cinv π _ _ hπD hcomm hK f
  have hGp : ∀ f, SequenceOperators.Gp S hG (fun _ => True) (fun W => LogM (W : Matrix (Fin N) (Fin N) ℂ)) U 1
      Set.univ f = a ^ 2 • π (G' f) := fun f => by
    rw [Gp_eq S hG U Set.univ hcomm hK]; rfl
  rw [hGp, hGp, hP, hP, LinearMap.map_smul₂, map_smul, hπs, Gp'_symm S.toDomSeq U (Wf S U) Set.univ hK, ← hπG]

end SFBounds
end CoreLean

end
