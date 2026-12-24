/-
`prop:sf-vector` of BALABAN_CORE.tex, the hypothesis (H1) of `prop:sf-bounds` for the operator `G` on `1`-forms in
the fine model (`a₀ = 1`): `eq:sf-vector-decay` (`decay_U_comp`) in the norms of `prop:sf-bounds` for `m = 4`,
the `1`-forms being the families of their components.

* `wnorm_eq`, `gradNorm_eq`, `wInv_expA`, `Knorm_eq`: the norms of `lem:sf-vector-decay` are `N` times those of
  `prop:sf-bounds` (`‖emb X‖² = N|X|²`);
* `piF1_src_pi`: `π(πJ + D^*_𝐔πK) = π(J + D^*_𝐔K)` for links in `G^c`;
* `H1_of_decay`: (H1) with `C_* = 6Lc⁻¹ + 1` from the decay bound with the constant `c⁻¹`.
-/
module

public import CoreLean.SFVectorH2

@[expose] public section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace SFBounds

open Lattices SeqDom Blocks SmallFieldBlocks SFBox SFBox.SeqDomBox SmallFieldDecay SmallFieldCoercivity
  SequenceOperators CompressedInverse SFLocal LocalLaplacian

variable (S : SeqDom) {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "NF" => SequenceAverages.N0 S
set_option quotPrecheck false in
local notation "jj" => (S.toDomSeq).sc

lemma wnorm_eq (A : Fin 4 → Site NF → Mat) : wnorm S A = N * wN S A := by
  unfold wnorm wN nsq
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [norm_emb_sq, ← Finset.mul_sum]
  push_cast; ring

lemma gradNorm_eq (A : Fin 4 → Site NF → Mat) : gradNorm S A = N * dN S A := by
  unfold gradNorm gbond dN nsq
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← emb_sub', norm_emb_sq]

lemma wInv_expA (ph : Site NF → ℝ) (J : Fin 4 → Site NF → Mat) : wInv S (expA S ph J) = N * fN S ph J := by
  unfold wInv fN nsq expA
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have h : ∀ μ, ‖emb (N := N) (((Real.exp (ph x) : ℝ) : ℂ) • J μ x)‖ ^ 2 = N * (Real.exp (2 * ph x) * hs2 (J μ x)) := by
    intro μ
    rw [emb_smul', norm_smul, mul_pow, norm_emb_sq, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      ← Real.exp_nat_mul]
    push_cast; ring_nf
  simp only [h, ← Finset.mul_sum]
  push_cast; ring

lemma Knorm_eq (ph : Site NF → ℝ) (K : Fin 4 → Fin 4 → Site NF → Mat) :
    Knorm S ph K = N * gN S ph (fun k ν x => K ν k x) := by
  calc Knorm S ph K = ∑ ν : Fin 4, ∑ x : Site NF, ∑ μ : Fin 4, Real.exp (2 * ph x) * (N * hs2 (K ν μ x)) := by
        unfold Knorm
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [Finset.sum_comm]
        simp only [norm_emb_sq]
    _ = ∑ x : Site NF, ∑ ν : Fin 4, ∑ μ : Fin 4, Real.exp (2 * ph x) * (N * hs2 (K ν μ x)) := Finset.sum_comm
    _ = N * gN S ph (fun k ν x => K ν k x) := by
        unfold gN nsq
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun μ _ => ?_
        ring

/-- `π` is idempotent. -/
lemma proj_idem [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (X : Mat) : piProj hG (piProj hG X) = piProj hG X :=
  proj_eq hG (proj_mem hG X) fun Z _ => by rw [sub_self, Matrix.mul_zero]; unfold ntr; simp

/-- `π(πJ + D^*_𝐔πK) = π(J + D^*_𝐔K)` for links in `G^c`. -/
lemma piF1_src_pi [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (X : Fin 4 → Site NF → Mat)
    (hUc : ∀ μ x, cfgX X μ x ∈ G.complexified) (J : Fin 4 → Site NF → Mat) (K : Fin 4 → Fin 4 → Site NF → Mat) :
    piF1 hG Set.univ ((fun μ x => piProj hG (J μ x)) + DsU S X (fun ν μ x => piProj hG (K ν μ x))) =
      piF1 hG Set.univ (J + DsU S X K) := by
  funext μ x
  rw [piF1_univ_apply, piF1_univ_apply]
  show piProj hG (piProj hG (J μ x) + DsU S X (fun ν μ x => piProj hG (K ν μ x)) μ x) =
    piProj hG (J μ x + DsU S X K μ x)
  rw [proj_add, proj_add, proj_idem]
  refine congrArg (piProj hG (J μ x) + ·) ?_
  simp only [DsU]
  rw [proj_sum, proj_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  have e : (fun x => piProj hG (K ν μ x)) = piF0 hG Set.univ (K ν μ) := (piF0_univ_eq S hG _).symm
  rw [e, Dbw_comm_pi S hG (cfgX X) hUc, proj_idem]

/-- **(H1) for `G`**: from the decay bound `√(‖∇e^φv‖² + ‖e^φv‖_w²) ≤ c⁻¹(‖e^φJ‖_{w⁻¹} + 3L‖e^φK‖)` for all
`πv = v`, `πT(𝐔)v = π(J + D^*_𝐔K)` and weights of the rate `δ₁`, the hypothesis (H1) of `prop:sf-bounds` holds for
`u = v`, `f = πJ`, `g_kν = πK_νk` with `C_* = 6Lc⁻¹ + 1`. -/
theorem H1_of_decay [NeZero N] {G : GaugeGroup N} (hG : G.LieInput) (X : Fin 4 → Site NF → Mat)
    (hUc : ∀ μ x, cfgX X μ x ∈ G.complexified) (T : Module.End ℂ (Fin 4 → Site NF → Mat)) {c δ₁ : ℝ} (hc : 0 < c)
    (hdec : ∀ ph : Site NF → ℝ, (∀ x x', |ph x - ph x'| ≤ δ₁ * S.dF x x') →
      ∀ (J : Fin 4 → Site NF → Mat) (K : Fin 4 → Fin 4 → Site NF → Mat) (v : Fin 4 → Site NF → Mat),
        piF1 hG Set.univ v = v → piF1 hG Set.univ (T v) = piF1 hG Set.univ (J + DsU S X K) →
          √(gradNorm S (expA S ph v) + wnorm S (expA S ph v)) ≤
            c⁻¹ * (√(wInv S (expA S ph J)) + 3 * S.L * √(Knorm S ph K)))
    (J : Fin 4 → Site NF → Mat) (K : Fin 4 → Fin 4 → Site NF → Mat) (v : Fin 4 → Site NF → Mat)
    (hv : piF1 hG Set.univ v = v) (hT : piF1 hG Set.univ (T v) = piF1 hG Set.univ (J + DsU S X K))
    (ph : Site NF → ℝ) (hph : ∀ x x', |ph x - ph x'| ≤ δ₁ * S.dF x x') :
    √(wN S (eF S ph v)) + √(dN S (eF S ph v)) ≤
      (6 * S.L * c⁻¹ + 1) * (√(fN S ph (fun k x => piProj hG (J k x))) +
        √(gN S ph (fun k ν x => piProj hG (K ν k x)))) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  set J' : Fin 4 → Site NF → Mat := fun μ x => piProj hG (J μ x)
  set K' : Fin 4 → Fin 4 → Site NF → Mat := fun ν μ x => piProj hG (K ν μ x)
  have hT' : piF1 hG Set.univ (T v) = piF1 hG Set.univ (J' + DsU S X K') := by
    rw [hT, piF1_src_pi S hG X hUc]
  have h := hdec ph hph J' K' v hv hT'
  have heF : eF S ph v = expA S ph v := rfl
  rw [gradNorm_eq, wnorm_eq, wInv_expA, Knorm_eq, ← mul_add, Real.sqrt_mul hN0.le, Real.sqrt_mul hN0.le,
    Real.sqrt_mul hN0.le] at h
  have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.2 hN0
  set a := wN S (eF S ph v)
  set b := dN S (eF S ph v)
  set F := fN S ph J'
  set Gg := gN S ph (fun k ν x => K' ν k x)
  have ha : 0 ≤ a := wN_nonneg S _
  have hb : 0 ≤ b := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => nsq_nonneg _
  have h2 : √(b + a) ≤ c⁻¹ * (√F + 3 * S.L * √Gg) := by
    rw [heF] at *
    have : √(N : ℝ) * √(b + a) ≤ √(N : ℝ) * (c⁻¹ * (√F + 3 * S.L * √Gg)) := by
      calc √(N : ℝ) * √(b + a) ≤ c⁻¹ * (√(N : ℝ) * √F + 3 * S.L * (√(N : ℝ) * √Gg)) := h
        _ = √(N : ℝ) * (c⁻¹ * (√F + 3 * S.L * √Gg)) := by ring
    exact le_of_mul_le_mul_left this hsN
  have hsum : √a + √b ≤ 2 * √(b + a) := by
    have h1 : √a ≤ √(b + a) := Real.sqrt_le_sqrt (by linarith)
    have h2 : √b ≤ √(b + a) := Real.sqrt_le_sqrt (by linarith)
    linarith
  have hF := Real.sqrt_nonneg F
  have hG := Real.sqrt_nonneg Gg
  have hci : 0 ≤ c⁻¹ := inv_nonneg.2 hc.le
  calc √a + √b ≤ 2 * (c⁻¹ * (√F + 3 * S.L * √Gg)) := hsum.trans (by linarith)
    _ ≤ (6 * S.L * c⁻¹) * (√F + √Gg) := by nlinarith [mul_nonneg hci hF, mul_nonneg hci hG]
    _ ≤ (6 * S.L * c⁻¹ + 1) * (√F + √Gg) := by nlinarith

end SFBounds
end CoreLean

end
