module

public import CoreLean.WalkFirstLocal
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Topology.Algebra.Star.Unitary

@[expose] public section

/-! # `lem:transposed-walks`: the Laplacian of the first factor at a configuration small on its cube

BALABAN_CORE.tex, proof of `lem:transposed-walks` (l. 10113–10125, the bound of `Δ_𝐔F_□u` in
`eq:transposed-factors`). `Δ_𝐔v(x) = Σ_μD^*_{𝐔,μ}D_{𝐔,μ}v(x)` reads `𝐔` on the bonds `(x, μ)`, `(x - e_μ, μ)` and `v` at
`x`, `x ± e_μ` (`lap_congr_at`, `lap_zero_at`). The output of `F_q = h_qG_qh_q` vanishes off the support of `h_q`; at a
point `y` of `𝐁` whose ball of radius `L^{j(y)}` meets that support the sites within `3L^{j(y)}` of `y` lie in `□̃⁵`
(`near_of_close`), and a site of `Δ(y)` and its neighbours lie within `L^{j(y)}` of `y` (`dinf_le_half`). So the bound of
`scalar_dirichlet_first_lap_sup_blocks` at a frame `V` which agrees with `U` on the bonds of `□̃⁵` holds at `U`
(`lap_first_local`).
* `lap_congr_at`, `lap_zero_at`, `half_succ_le`, `lap_first_local`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkLocal

open Lattices SeqDom SequenceAverages WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds SFBox
  CompressedInverse SequenceOperators

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **`Δ_𝐔v(x)` reads `𝐔` on the bonds `(x, μ)` and `(x - e_μ, μ)` only.** -/
lemma lap_congr_at {n : ℕ} [NeZero n] (a : ℂ) (U V : Config N n) (v : Site n → Mat) (x : Site n)
    (h : ∀ μ, U μ x = V μ x ∧ U μ (x - unit n μ) = V μ (x - unit n μ)) : Lap a U v x = Lap a V v x := by
  simp only [Lap, Dbw, Dfw, Config.val]
  refine Finset.sum_congr rfl fun μ _ => ?_
  simp only [(h μ).1, (h μ).2]

/-- **`Δ_𝐔v(x) = 0` when `v` vanishes at `x` and its neighbours.** -/
lemma lap_zero_at {n : ℕ} [NeZero n] (a : ℂ) (U : Config N n) (v : Site n → Mat) (x : Site n)
    (h0 : v x = 0) (h : ∀ μ, v (x + unit n μ) = 0 ∧ v (x - unit n μ) = 0) : Lap a U v x = 0 := by
  simp only [Lap, Dbw, Dfw, Config.val, Bool.false_eq_true, ↓reduceIte, (h _).1, (h _).2, h0, sub_add_cancel,
    Ad, Units.val_inv_eq_inv_val]
  simp

lemma half_succ_le (L j : ℕ) (hL : 0 < L) : Blocks.half L j + 1 ≤ L ^ j := by
  unfold Blocks.half
  have h1 := Nat.div_le_self (L ^ j - 1) 2
  have h2 : 1 ≤ L ^ j := Nat.one_le_pow _ _ hL
  omega

variable {S : SeqDom} (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R) {e m' : ℕ} (hme : m' + 1 ≤ e)
  (heM : e + 1 ≤ S.mM) {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

/-- **The Laplacian of the first factor at a configuration which agrees with a frame on `□̃⁵`.** -/
theorem lap_first_local [NeZero N] (hM₃ : 3 ≤ S.mM) (hm : 2 ≤ m') (he : 2 ≤ e) (hR₀ : 21 * S.L ≤ S.L ^ (e - m'))
    (hWD : WideDom S (S.ef ⁻¹' ΩD)) {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hLip : ∀ a b, |prof a - prof b| ≤ C₁ * |a - b|)
    (hC₂ : 0 ≤ C₂) (hSecond : ∀ x a b, |prof (x + a + b) - prof (x + a) - prof (x + b) + prof x| ≤ C₂ * (|a| * |b|))
    (U V : Config N (SequenceAverages.N0 S)) (α : ℝ) (hdat : RetainedScalarWalkData S hM hR hme heM hD V α)
    (q : (WalkBridge.toScales S hM hR).Idx) (hq : (toDomainsDirichlet S hM hR hD).InD q)
    (hUV : ∀ μ x, x ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 →
      x + unit _ μ ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 → U μ x = V μ x)
    (f : Site (SequenceAverages.N0 S) → Mat) (y : Bp S) :
    nrmB S (Lap 1 U ((hCDir (N := N) S hM hR hD q * cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
        (scalarCubeOp hM hR hme heM hD U q) * hCDir (N := N) S hM hR hD q) f)) y ≤
      scalarWalkLapCoeff S N (dsf0 S) α C₁ C₂ * ∑ z ∈ ptsB hM hR q,
        Real.exp (-(7 / 8 * dsf0 S * S.dF y.1 z.1)) * nrmB S f z := by
  have hK := (scalar_dirichlet_factor_local hM hR hme heM hD U V hM₃ hm he hR₀ hWD q hUV).1
  have hV := scalar_dirichlet_first_lap_sup_blocks hM hR hme heM hD V hM₃ hC₁ hLip hC₂ hSecond
    (fun r hr => (hdat.cubes r hr).2.2) (fun r hr => (hdat.cubes r hr).1) q f y
  refine le_trans (le_of_eq ?_) hV
  have hKV : cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD U q) =
      cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q)) (scalarCubeOp hM hR hme heM hD V q) := hK
  rw [hKV]
  obtain ⟨v, hv⟩ : ∃ v, v = (hCDir (N := N) S hM hR hD q * cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD V q) * hCDir (N := N) S hM hR hD q) f := ⟨_, rfl⟩
  rw [← hv]
  have hvz : ∀ z, hWDir S hM hR hD q z = 0 → v z = 0 := fun z hz => by
    have h0 : ∀ g : Site (SequenceAverages.N0 S) → Mat, hCDir (N := N) S hM hR hD q g z = 0 := fun g => by
      show (hWDir S hM hR hD q z : ℂ) • g z = 0
      rw [hz]; simp
    rw [hv, Module.End.mul_apply]
    exact h0 _
  have hq' := inD_of_inDdir S hM hR hD hq
  have key : ∀ x ∈ Blk S.toDomSeq ((S.toDomSeq).sc y.1) y.1, Lap 1 U v x = Lap 1 V v x := by
    intro x hx
    have hxd : Blocks.dinf x y.1 ≤ Blocks.half S.L ((S.toDomSeq).sc y.1) := SFBounds.dinf_le_half S hx
    have hhalf := half_succ_le S.L ((S.toDomSeq).sc y.1) S.Lpos
    have hnb : ∀ μ, Blocks.dinf (x + unit _ μ) y.1 ≤ S.L ^ (S.toDomSeq).sc y.1 ∧
        Blocks.dinf (x - unit _ μ) y.1 ≤ S.L ^ (S.toDomSeq).sc y.1 := fun μ =>
      ⟨(Blocks.dinf_triangle _ x _).trans (by have := dinf_add_unit x μ; omega),
        (Blocks.dinf_triangle _ x _).trans (by have := dinf_sub_unit x μ; omega)⟩
    have hx0 : Blocks.dinf x y.1 ≤ S.L ^ (S.toDomSeq).sc y.1 := by omega
    by_cases hnear : ∃ x2 : Site (SequenceAverages.N0 S),
        (Blocks.dinf x2 y.1 : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y.1 ∧ hWDir S hM hR hD q x2 ≠ 0
    · obtain ⟨x2, hx2, hh⟩ := hnear
      have hh' := dir_cutoff_ne_zero hM hR hD hh
      have hin : ∀ p : Site (SequenceAverages.N0 S), Blocks.dinf p y.1 ≤ S.L ^ S.toDomSeq.sc y.1 →
          p ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 := by
        intro p hp
        have hp' : (Blocks.dinf p y.1 : ℝ) ≤ 3 * (S.L : ℝ) ^ (S.toDomSeq).sc y.1 := by
          have : (Blocks.dinf p y.1 : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y.1 := by exact_mod_cast hp
          have h0 : (0 : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc y.1 := by positivity
          linarith
        have hd := near_of_close hM hR hq' hM₃ hx2 (by rw [SFBounds.dinf_self'' S]; omega) hh' hp'
        show dist (S.ef p) (cubeC hM hR (q := q)) ≤ ((5 : ℕ) + 1 : ℝ) * sM S q.1
        have := sM_pos (S := S) q.1
        push_cast; linarith
      refine lap_congr_at 1 U V v x fun μ => ⟨hUV μ x (hin x hx0) (hin _ (hnb μ).1), ?_⟩
      refine hUV μ (x - unit _ μ) (hin _ (hnb μ).2) ?_
      rw [sub_add_cancel]; exact hin x hx0
    · push_neg at hnear
      have hz : ∀ p : Site (SequenceAverages.N0 S), Blocks.dinf p y.1 ≤ S.L ^ S.toDomSeq.sc y.1 → v p = 0 :=
        fun p hp => hvz p (hnear p (by exact_mod_cast hp))
      rw [lap_zero_at 1 U v x (hz x hx0) fun μ => ⟨hz _ (hnb μ).1, hz _ (hnb μ).2⟩,
        lap_zero_at 1 V v x (hz x hx0) fun μ => ⟨hz _ (hnb μ).1, hz _ (hnb μ).2⟩]
  unfold nrmB
  exact congrArg NNReal.toReal (Finset.sup_congr rfl fun x hx => by rw [key x hx])

end WalkLocal
end CoreLean

end
