module

public import CoreLean.ParamCanonical
public import CoreLean.ParamFieldP

@[expose] public section

/-!
# `prop:parameter-field`(vi): the norms under `Ad_u` and the linearising step

For a gauge transformation with `‖Ad_{u(x)}‖ ≤ 16` the norms of the fixed points grow by at most `16`
(`landauValueNorm_Ad_le`, `landauFieldNorm_gauge_le`, `layerNorm_rowAd_le`). If the remainder of the constraint is
covariant on the arguments which occur, the canonical linearising step at the transformed pair is the conjugate of the
one at the given pair on the ball of a sixteenth of the radius (`tripleDcan_gauge`): the conjugate is a solution, its
size is at most `16` times the size of the argument by the bound `‖D(A)‖ ≤ u[A]`, and the solution is unique in the
ball of the radius.
-/

open scoped Classical Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages SequenceIndex WalkLocal SequenceOperators ConcretePairing PairConcrete
  MultiscaleAverages Filter Topology

variable {N : ℕ} [NeZero N] {S : SeqDom} {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ
local notation "Forms" => Form1 N (SequenceAverages.N0 S)
local notation "Torus" => Tor (ellT S.L S.mT)
local notation "u[" A "]" => landauValueNorm (fun _ => 1) (-1) A

/-- **A supremum norm grows by at most `16` under `Ad_u`.** -/
theorem landauValueNorm_Ad_le {ι : Type*} [Finite ι] [Nonempty ι] (w : Bp S → ℝ) (hw : ∀ p, 0 ≤ w p) (σ : ℝ)
    {u : Site (SequenceAverages.N0 S) → GLN} (h16 : ∀ x (Y : Mat), ‖Ad (u x) Y‖ ≤ 16 * ‖Y‖)
    (f : ι → Site (SequenceAverages.N0 S) → Mat) :
    landauValueNorm w σ (fun i x => Ad (u x) (f i x)) ≤ 16 * landauValueNorm w σ f := by
  refine landauValueNorm_le w σ _ fun i x => ?_
  have hc : 0 ≤ landauSiteWeight w x * vectorBlockSpacing S x ^ (-σ) :=
    mul_nonneg (hw _) (Real.rpow_nonneg (vectorBlockSpacing_pos S x).le _)
  calc landauSiteWeight w x * vectorBlockSpacing S x ^ (-σ) * ‖Ad (u x) (f i x)‖
      ≤ landauSiteWeight w x * vectorBlockSpacing S x ^ (-σ) * (16 * ‖f i x‖) :=
        mul_le_mul_of_nonneg_left (h16 x _) hc
    _ = 16 * (landauSiteWeight w x * vectorBlockSpacing S x ^ (-σ) * ‖f i x‖) := by ring
    _ ≤ 16 * landauValueNorm w σ f :=
        mul_le_mul_of_nonneg_left (landauValue_sample_le w σ f i x) (by norm_num)

/-- **The field norm grows by at most `16` under `Ad_u`** (the covariant differences are conjugated). -/
theorem landauFieldNorm_gauge_le (V : Config N (SequenceAverages.N0 S)) (w : Bp S → ℝ) (hw : ∀ p, 0 ≤ w p)
    {u : Site (SequenceAverages.N0 S) → GLN} (h16 : ∀ x (Y : Mat), ‖Ad (u x) Y‖ ≤ 16 * ‖Y‖) (A : Forms) :
    landauFieldNorm (V.gauge u) w (AdF1 u A) ≤ 16 * landauFieldNorm V w A := by
  have hD : (fun i : Fin 4 × Fin 4 => Dfw (aC S) (V.gauge u) i.1 (AdF1 u A i.2)) =
      fun i x => Ad (u x) (Dfw (aC S) V i.1 (A i.2) x) := by
    funext i x
    exact congrFun (Dfw_gauge (aC S) V u i.1 (A i.2)) x
  unfold landauFieldNorm
  rw [hD, mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 16)]
  exact max_le_max (landauValueNorm_Ad_le w hw (-1) h16 A) (landauValueNorm_Ad_le w hw (-2) h16 _)

/-- **The layer norm grows by at most `16` under `Ad_u`.** -/
theorem layerNorm_rowAd_le (Z : Set Torus) (w : Bp S → ℝ) (hw : ∀ p, 0 ≤ w p)
    {u : Site (SequenceAverages.N0 S) → GLN} (h16 : ∀ x (Y : Mat), ‖Ad (u x) Y‖ ≤ 16 * ‖Y‖)
    (ν : retainedTripleSetRows (S := S) Z → Mat) :
    retainedTripleSetLayerNorm Z w (rowAd Z u ν) ≤ 16 * retainedTripleSetLayerNorm Z w ν := by
  have hn := retainedTripleSetLayerNorm_nonneg Z w hw ν
  refine (retainedTripleSetLayerNorm_le Z w _ (by positivity)).2 fun c => ?_
  have ha : 0 ≤ retainedAverageLayerWeight S w (-1) c.val :=
    mul_nonneg (hw _) (Real.rpow_nonneg c.val.ac_pos.le _)
  have hb := (retainedTripleSetLayerNorm_le Z w ν hn).1 le_rfl c
  calc retainedAverageLayerWeight S w (-1) c.val * ‖rowAd Z u ν c‖
      ≤ retainedAverageLayerWeight S w (-1) c.val * (16 * ‖ν c‖) := mul_le_mul_of_nonneg_left (h16 _ _) ha
    _ = 16 * (retainedAverageLayerWeight S w (-1) c.val * ‖ν c‖) := by ring
    _ ≤ 16 * retainedTripleSetLayerNorm Z w ν := mul_le_mul_of_nonneg_left hb (by norm_num)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {hG : G.LieInput} {Z : Set (Tor (ellT S.L S.mT))}
  {q₀ : E} {V V' : E → Config N (SequenceAverages.N0 S)}
  {s s' : E → Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)}
  {op op' : E → RetainedTripleSetOperators hG Z}
  {β B θ γ c₄ κ κ' a₅ C₇ ρ : ℝ}
  {D D' : E × retainedTripleFineSpace hG Z → (retainedTripleSetRows Z → Matrix (Fin N) (Fin N) ℂ)}

/-- **The canonical linearising step is covariant** on the ball of a sixteenth of the radius. -/
theorem tripleDcan_gauge (hFP : RetainedTripleSetFixedPointsAtD hG Z q₀ V s op β B θ γ c₄ κ κ' a₅ C₇ D)
    (hX : ∀ A : retainedTripleFineSpace hG Z, u[A.val] ≤ retainedLinearisingRadius S.L c₄ κ κ' B →
      retainedTripleSetLayerNorm Z (fun _ => 1) (D (q₀, A)) ≤ u[A.val])
    (hFP' : RetainedTripleSetFixedPointsAtD hG Z q₀ V' s' op' β B θ γ c₄ κ κ' a₅ C₇ D')
    {u : Site (SequenceAverages.N0 S) → GLN} (hu : ∀ x, u x ∈ G.complexified)
    (h16 : ∀ x (Y : Mat), ‖Ad (u x) Y‖ ≤ 16 * ‖Y‖) (hρ : ρ ≤ retainedLinearisingRadius S.L c₄ κ κ' B / 16)
    (hH : ∀ ν, ((op' q₀).H (rowAd Z u ν)).val = AdF1 u ((op q₀).H ν).val)
    (hRem : ∀ (A : retainedTripleFineSpace hG Z) (ν : retainedTripleSetRows Z → Mat),
      u[A.val] ≤ ρ → retainedTripleSetLayerNorm Z (fun _ => 1) ν ≤ ρ →
      (∀ c, ν c ∈ G.lieC) →
      retainedTripleSetRemainder Z (V' q₀) (AdF1 u (A - (op q₀).H ν).val) =
        rowAd Z u (retainedTripleSetRemainder Z (V q₀) (A - (op q₀).H ν).val))
    (A A' : retainedTripleFineSpace hG Z) (hA' : A'.val = AdF1 u A.val)
    (hA : u[A.val] ≤ ρ) :
    tripleDcan hG Z (V' q₀) (op' q₀) (retainedLinearisingRadius S.L c₄ κ κ' B) A' =
      rowAd Z u (tripleDcan hG Z (V q₀) (op q₀) (retainedLinearisingRadius S.L c₄ κ κ' B) A) := by
  set a₃ := retainedLinearisingRadius S.L c₄ κ κ' B
  have hu0 : 0 ≤ u[A.val] := landauValueNorm_nonneg (fun _ => 1) (fun _ => zero_le_one) (-1) A.val
  have ha₃ : 0 ≤ a₃ := by linarith only [hu0, hA, hρ]
  have hA₃ : u[A.val] ≤ a₃ := by linarith only [hu0, hA, hρ]
  rw [tripleDcan_eq_base hFP hA₃]
  set ν := D (q₀, A)
  have hFP0 := hFP
  unfold RetainedTripleSetFixedPointsAtD RetainedTripleFixedPointsForAtD at hFP0
  obtain ⟨-, hEq, hLie, -, -⟩ := hFP0.1 A hA₃
  have hνb : retainedTripleSetLayerNorm Z (fun _ => 1) ν ≤ ρ := (hX A hA₃).trans hA
  -- the conjugate is a solution at the transformed pair
  have hLie' : ∀ c, rowAd Z u ν c ∈ G.lieC := fun c => GaugeGroup.Ad_mem_lieC hG (hu _) (hLie c)
  have hb' : retainedTripleSetLayerNorm Z (fun _ => 1) (rowAd Z u ν) ≤ a₃ :=
    (layerNorm_rowAd_le Z _ (fun _ => zero_le_one) h16 ν).trans (by linarith only [hνb, hρ])
  have hsub : (A' - (op' q₀).H (rowAd Z u ν)).val = AdF1 u (A - (op q₀).H ν).val := by
    rw [Submodule.coe_sub, Submodule.coe_sub, hA', hH]
    funext μ x; simp only [AdF1, Pi.sub_apply, Ad_sub]
  have hfix : rowAd Z u ν = retainedTripleSetRemainder Z (V' q₀) (A' - (op' q₀).H (rowAd Z u ν)).val := by
    have he : ν = retainedTripleSetRemainder Z (V q₀) (A - (op q₀).H ν).val := hEq.self_of_nhds
    rw [hsub, hRem A ν hA hνb hLie, ← he]
  have hA'b : u[A'.val] ≤ a₃ := by
    rw [hA']
    have h := landauValueNorm_Ad_le (fun _ => (1 : ℝ)) (fun _ => zero_le_one) (-1) h16 A.val
    exact h.trans (by linarith only [hA, hρ])
  exact tripleDcan_eq_of hFP' hA'b hLie' hb' hfix

end WalkFamilies
end CoreLean
