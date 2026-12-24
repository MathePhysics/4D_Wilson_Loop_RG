module

public import CoreLean.WalkFieldLocal
public import CoreLean.WalkScalarFrameData
public import CoreLean.WalkScalarDirichletHolderBounds
public import CoreLean.WalkScalarDirichletLaplacian

@[expose] public section

/-! # The field norm of the first factor of a walk of `G'`

BALABAN_CORE.tex, l. 9822–9826 (`lem:scalar-walk-expansion`): the field norm `N_y` of `u = G'_□λ` is bounded by its
value, the supremum of its gradient, and the Hölder norms of the pieces `ζ_{y''}∇u`, each with the decay of the
source; the source is the sum of its pieces on the blocks.

* `pend_eq_getLast`, `hol_chunks`, `ball_transport`: the transports along the shortest paths of `Δ̃(y)` from those
  along the paths of length at most `L^{j(y)}` (eight pieces, the factor `2⁸`);
* `blockPiece`, `sum_blockPiece`, …: a source as the sum of its restrictions to the blocks;
* `holderNorm_fin4_le`: the Hölder norm of a family over the four directions;
* `near_points`: two points of `𝐁` whose neighbourhoods meet are at the weighted distance `≤ 8L³`, their scales
  differing by at most `2`; `exp_shift`: the triangle inequality in the exponential;
* `first_factor_fieldNorm`: `N_y(Tf) ≤ a₀^{-1}K a_yΣ_ze^{-rd(y,z)}[f]_z` from the bounds of `T` on sources of one
  block (value, gradient, Hölder norms of the pieces) and the transports. -/

namespace CoreLean.WalkLocal

open Lattices SeqDom SequenceAverages SFBounds Transports SmallFieldBlocks
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} {S : SeqDom}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The end of a nonempty path is the end of its last bond. -/
lemma pend_eq_getLast {n : ℕ} [NeZero n] :
    ∀ (x : Site n) (l : List (Bond n)) (hne : l ≠ []), pend x l = (l.getLast hne).plus
  | _, [], hne => absurd rfl hne
  | x, [b], _ => by simp [pend]
  | x, b :: b' :: t, _ => by
    simp only [pend, List.getLast_cons_cons]
    exact pend_eq_getLast b.plus (b' :: t) (by simp)

/-- **Transports along paths in pieces**: if the paths of length at most `ℓ` starting at the sites with `P` move no
matrix by more than the factor `2`, then a path of length at most `kℓ` all of whose sites have `P` moves no matrix by
more than `2^k`. -/
lemma hol_chunks {U : Config N (SequenceAverages.N0 S)} (P : Fine → Prop) {ℓ : ℕ}
    (h : ∀ x (γ : List (Bond (SequenceAverages.N0 S))), P x → IsPath x γ → γ.length ≤ ℓ →
      ∀ Z : Mat, ‖Ad (U.hol γ) Z‖ ≤ 2 * ‖Z‖) :
    ∀ (k : ℕ) (x : Fine) (γ : List (Bond (SequenceAverages.N0 S))), IsPath x γ → P x →
      (∀ b ∈ γ, P b.plus) → γ.length ≤ k * ℓ → ∀ Z : Mat, ‖Ad (U.hol γ) Z‖ ≤ 2 ^ k * ‖Z‖ := by
  intro k
  induction k with
  | zero =>
    intro x γ _ _ _ hl Z
    have : γ = [] := List.eq_nil_of_length_eq_zero (by simpa using hl)
    subst this
    simp [Config.hol, Ad]
  | succ k ih =>
    intro x γ hγ hx hb hl Z
    have hsplit : γ = γ.take ℓ ++ γ.drop ℓ := (List.take_append_drop ℓ γ).symm
    have hpath := isPath_append.1 (hsplit ▸ hγ)
    have hhol : U.hol γ = U.hol (γ.take ℓ) * U.hol (γ.drop ℓ) := by
      conv_lhs => rw [hsplit]
      simp [Config.hol, List.map_append, List.prod_append]
    -- the start of the rest
    have hP2 : P (pend x (γ.take ℓ)) := by
      rcases Nat.eq_zero_or_pos (γ.take ℓ).length with h0 | hpos
      · rw [List.length_eq_zero_iff.1 h0]; exact hx
      · have hne : γ.take ℓ ≠ [] := List.ne_nil_of_length_pos hpos
        have hlast : pend x (γ.take ℓ) = ((γ.take ℓ).getLast hne).plus := pend_eq_getLast x _ hne
        rw [hlast]
        exact hb _ (List.mem_of_mem_take (List.getLast_mem hne))
    rw [hhol, Ad_mul]
    have h1 := h x (γ.take ℓ) hx hpath.1 (List.length_take_le _ _) (Ad (U.hol (γ.drop ℓ)) Z)
    have h2 := ih (pend x (γ.take ℓ)) (γ.drop ℓ) hpath.2 hP2
      (fun b hbd => hb b (List.mem_of_mem_drop hbd))
      (by rw [List.length_drop]; have := hl; rw [Nat.succ_mul] at this; omega) Z
    calc ‖Ad (U.hol (γ.take ℓ)) (Ad (U.hol (γ.drop ℓ)) Z)‖ ≤ 2 * ‖Ad (U.hol (γ.drop ℓ)) Z‖ := h1
      _ ≤ 2 * (2 ^ k * ‖Z‖) := mul_le_mul_of_nonneg_left h2 (by norm_num)
      _ = 2 ^ (k + 1) * ‖Z‖ := by ring

/-- **The transports along the shortest paths in `Δ̃(y)`** move no matrix by more than the factor `2⁸` when those
along the paths of length at most `L^{j(y)}` starting in `Δ̃(y)` move none by more than `2`: such a path has the
length `|x − x'|₁ ≤ 4|x − x'|_∞ < 8L^{j(y)}` and stays in `Δ̃(y)` (`path_in_cube`), and it is cut into eight pieces. -/
lemma ball_transport (hLT : 10 < S.L ^ S.mT) {V : Config N (SequenceAverages.N0 S)} (y : Bp S)
    (hV : VectorBlockTransports S V y 2) :
    ∀ x x' (γ : List (Bond (SequenceAverages.N0 S))), Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 →
      Blocks.dinf x' y.1 < S.L ^ S.toDomSeq.sc y.1 → IsShortest x x' γ →
      ∀ Z : Mat, ‖Ad (V.hol γ) Z‖ ≤ 2 ^ 8 * ‖Z‖ := by
  intro x x' γ hx hx' hγ Z
  have hb := WalkFamilies.path_in_cube (Blocks.DomSeq.sc_le _ _) hLT hγ hx hx'
  have hpos : 0 < S.L ^ S.toDomSeq.sc y.1 := pow_pos S.Lpos _
  have hlen : γ.length ≤ 8 * S.L ^ S.toDomSeq.sc y.1 := by
    rw [hγ.2.2]
    have h1 := WalkFamilies.d1_le_four_dinf' x x'
    have h2 := Blocks.dinf_triangle x y.1 x'
    rw [Blocks.dinf_comm y.1 x'] at h2
    omega
  exact hol_chunks (fun z => Blocks.dinf z y.1 < S.L ^ S.toDomSeq.sc y.1)
    (fun z γ' hz hp hl Z' => hV z γ' (Or.inl hz) hp hl Z') 8 x γ hγ.1 hx
    (fun b hbγ => by have := (hb b hbγ).2; omega) hlen Z

open Classical in
/-- The restriction of a source to the block `Δ(z)`. -/
noncomputable def blockPiece (f : Fine → Mat) (z : Bp S) : Fine → Mat :=
  fun x => if x ∈ Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1 then f x else 0

open Classical in
/-- **A source is the sum of its restrictions to the blocks**: every site lies in exactly one block `Δ(z)`, `z ∈ 𝐁`. -/
lemma sum_blockPiece (f : Fine → Mat) : ∑ z : Bp S, blockPiece f z = f := by
  funext x
  rw [Finset.sum_apply]
  let z0 : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  rw [Finset.sum_eq_single z0]
  · simp only [blockPiece, z0, if_pos (mem_blk_bc S x)]
  · intro z _ hz
    simp only [blockPiece]
    rw [if_neg]
    intro hx
    exact hz (Subtype.ext ((bc_of_mem_blk S.toDomSeq z.2 hx).symm))
  · intro h; exact absurd (Finset.mem_univ _) h

open Classical in
lemma blockPiece_of_not_mem (f : Fine → Mat) (z : Bp S) {x : Fine}
    (hx : x ∉ Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1) : blockPiece f z x = 0 := by
  simp only [blockPiece, if_neg hx]

open Classical in
lemma blockPiece_far (f : Fine → Mat) (z : Bp S) {x : Fine} (hx : aB S z ≤ (Blocks.dinf x z.1 : ℝ)) :
    blockPiece f z x = 0 := by
  refine blockPiece_of_not_mem f z fun hb => ?_
  have := SFBounds.dinf_lt_of_blk S hb
  dsimp only [aB] at hx
  linarith

open Classical in
lemma norm_blockPiece_le (f : Fine → Mat) (z : Bp S) (x : Fine) : ‖blockPiece f z x‖ ≤ nrmB S f z := by
  by_cases hx : x ∈ Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1
  · simp only [blockPiece, if_pos hx]; exact norm_le_nrmB f z hx
  · simp only [blockPiece, if_neg hx, norm_zero]; exact nrmB_nonneg _ _

/-- The Hölder norm of a family over the four directions is at most the sum of the Hölder norms of its members. -/
lemma holderNorm_fin4_le {L j : ℕ} {U : Config N (SequenceAverages.N0 S)} {β : ℝ} (f : Fin 4 → Fine → Mat) :
    holderNorm L j U β f ≤ ∑ μ, holderNorm L j U β (fun (_ : Unit) => f μ) := by
  refine (holderNorm_le_iff (Finset.sum_nonneg fun _ _ => holderNorm_nonneg)).2 fun μ x x' γ hne hd hγ => ?_
  have h1 := Transports.le_holderNorm (U := U) (β := β) (f := fun (_ : Unit) => f μ) () hne hd hγ
  exact h1.trans (Finset.single_le_sum (f := fun μ => holderNorm L j U β (fun (_ : Unit) => f μ))
    (fun _ _ => holderNorm_nonneg) (Finset.mem_univ μ))

/-- **Two points of `𝐁` whose blocks' neighbourhoods meet** are at the weighted distance at most `8L³`, and their
scales differ by at most `2` (`near_scale_two`, `dF_le_near` with `c = 2L²`). -/
lemma near_points (hRM : 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) {y p : Bp S} {z : Fine}
    (hzy : Blocks.dinf z y.1 < S.L ^ S.toDomSeq.sc y.1) (hzp : Blocks.dinf z p.1 < S.L ^ S.toDomSeq.sc p.1) :
    S.dF y.1 p.1 ≤ 8 * (S.L : ℝ) ^ 3 ∧ S.toDomSeq.sc y.1 ≤ S.toDomSeq.sc p.1 + 2 ∧
      S.toDomSeq.sc p.1 ≤ S.toDomSeq.sc y.1 + 2 := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hL3 : (3 : ℝ) ≤ S.L := by exact_mod_cast S.three_le_L
  have hRM8 : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by nlinarith
  have hzy' : (Blocks.dinf z y.1 : ℝ) < (S.L : ℝ) ^ S.toDomSeq.sc y.1 := by exact_mod_cast hzy
  have hzp' : (Blocks.dinf z p.1 : ℝ) < (S.L : ℝ) ^ S.toDomSeq.sc p.1 := by exact_mod_cast hzp
  have a1 := SFBounds.near_scale_two S hRM8 (y' := y.1) (z := z) (by
    have h0 : (0 : ℝ) ≤ (S.L : ℝ) ^ S.toDomSeq.sc y.1 := by positivity
    linarith)
  have a2 := SFBounds.near_scale_two S hRM8 (y' := p.1) (z := z) (by
    have h0 : (0 : ℝ) ≤ (S.L : ℝ) ^ S.toDomSeq.sc p.1 := by positivity
    linarith)
  have hjy : S.toDomSeq.sc y.1 ≤ S.toDomSeq.sc p.1 + 2 := by omega
  have hjp : S.toDomSeq.sc p.1 ≤ S.toDomSeq.sc y.1 + 2 := by omega
  refine ⟨?_, hjy, hjp⟩
  set j := S.toDomSeq.sc y.1
  have hLp : (S.L : ℝ) ^ S.toDomSeq.sc p.1 ≤ (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ j := by
    rw [← pow_add]; exact pow_le_pow_right₀ hL1 (by omega)
  have hdyp : (Blocks.dinf y.1 p.1 : ℝ) < 2 * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ j := by
    have ht := Blocks.dinf_triangle y.1 z p.1
    rw [Blocks.dinf_comm y.1 z] at ht
    have ht' : (Blocks.dinf y.1 p.1 : ℝ) ≤ Blocks.dinf z y.1 + Blocks.dinf z p.1 := by exact_mod_cast ht
    have hLj : (S.L : ℝ) ^ j ≤ (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ j :=
      le_mul_of_one_le_left (by positivity) (one_le_pow₀ hL1)
    linarith
  have hc : 2 * (S.L : ℝ) ^ 2 * S.L ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by nlinarith
  have h := S.dF_le_near hc y.1 p.1 hdyp
  refine h.trans ?_
  have hd1 : (Blocks.d1 y.1 p.1 : ℝ) ≤ 4 * Blocks.dinf y.1 p.1 := by
    exact_mod_cast WalkFamilies.d1_le_four_dinf' y.1 p.1
  have hpos : (0 : ℝ) < (S.L : ℝ) ^ (j - 1) := by positivity
  rw [div_le_iff₀ hpos]
  have hjj : (S.L : ℝ) ^ j ≤ (S.L : ℝ) * (S.L : ℝ) ^ (j - 1) := by
    rw [← pow_succ']; exact pow_le_pow_right₀ hL1 (by omega)
  calc (Blocks.d1 y.1 p.1 : ℝ) ≤ 4 * (2 * (S.L : ℝ) ^ 2 * (S.L : ℝ) ^ j) := by linarith
    _ ≤ 4 * (2 * (S.L : ℝ) ^ 2 * ((S.L : ℝ) * (S.L : ℝ) ^ (j - 1))) := by gcongr
    _ = 8 * (S.L : ℝ) ^ 3 * (S.L : ℝ) ^ (j - 1) := by ring

/-- `e^{-ρd(w, z)} ≤ e^{ρd(y, w)}e^{-ρd(y, z)}` (the triangle inequality of `d_F`). -/
lemma exp_shift (ρ : ℝ) (hρ : 0 ≤ ρ) (y w z : Fine) :
    Real.exp (-(ρ * S.dF w z)) ≤ Real.exp (ρ * S.dF y w) * Real.exp (-(ρ * S.dF y z)) := by
  rw [← Real.exp_add]
  refine Real.exp_le_exp.2 ?_
  have := S.dF_triangle y w z
  nlinarith

open Classical in
/-- **The field norm of the first factor of a walk** (core l. 9822–9826) from its bounds on the sources of one block:
for a linear `T` with the value bound `cv a_y²Σ_ze^{-ρd(y,z)}[f]_z`, the gradient bound `cg a_w e^{-(ρ/2)d(w,z)}A` and
the Hölder bound `ch a_p e^{-rd(p,z)}A` of the pieces `ζ_pD_1Tf` for sources `f` on one block `Δ(z)` with `‖f‖ ≤ A`,
and the transports of `V` in `Δ̃(y)`, `N_y(Tf) ≤ a₀^{-1}K a_y Σ_ze^{-rd(y,z)}[f]_z` with
`K = cv + cgL²E₁ + 96L²(4chL²E₂ + 257cgL²E₁)`, `E₁ = e^{4ρL³}`, `E₂ = e^{8rL³}`: the source is the sum of its block
pieces (`sum_blockPiece`), and the points of the pieces near `y` are at the weighted distance `≤ 8L³` with scales
differing by at most `2` (`near_points`). -/
theorem first_factor_fieldNorm (hLT : 10 < S.L ^ S.mT) (hRM : 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ))
    (V : Config N (SequenceAverages.N0 S)) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (T : (Fine → Mat) →ₗ[ℂ] (Fine → Mat)) {cv cg ch ρ r : ℝ} (hcv : 0 ≤ cv) (hcg : 0 ≤ cg) (hch : 0 ≤ ch)
    (hr : 0 ≤ r) (hrρ : r ≤ ρ / 2)
    (hval : ∀ (f : Fine → Mat) (y : Bp S), nrmB S (T f) y ≤
      cv * aB S y ^ 2 * ∑ z : Bp S, Real.exp (-(ρ * S.dF y.1 z.1)) * nrmB S f z)
    (hgrad : ∀ (μ : Fin 4) (f : Fine → Mat) (w z : Bp S),
      (∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1 → f x = 0) → ∀ A : ℝ, 0 ≤ A → (∀ x, ‖f x‖ ≤ A) →
      nrmB S (Dd true V μ (T f)) w ≤ cg * aB S w * Real.exp (-(ρ / 2 * S.dF w.1 z.1)) * A)
    (hhold : ∀ (μ : Fin 4) (f : Fine → Mat) (p z : Bp S),
      (∀ x, aB S z ≤ (Blocks.dinf x z.1 : ℝ) → f x = 0) → ∀ A : ℝ, 0 ≤ A → (∀ x, ‖f x‖ ≤ A) →
      holderNorm S.L (S.toDomSeq.sc p.1) V β
        (fun (_ : Unit) x => ((determiningCutoff p x : ℝ) : ℂ) • Dd true V μ (T f) x) ≤
        ch * aB S p * Real.exp (-(r * S.dF p.1 z.1)) * A)
    (y : Bp S) (hVT : VectorBlockTransports S V y 2) (f : Fine → Mat) :
    retainedBlockNorm V β (.field 1) (fun _ => T f) y ≤
      (SequenceAverages.a0 S)⁻¹ * ((cv + cg * (S.L : ℝ) ^ 2 * Real.exp (4 * ρ * (S.L : ℝ) ^ 3) +
        96 * (S.L : ℝ) ^ 2 * (4 * ch * (S.L : ℝ) ^ 2 * Real.exp (8 * r * (S.L : ℝ) ^ 3) +
          257 * (cg * (S.L : ℝ) ^ 2 * Real.exp (4 * ρ * (S.L : ℝ) ^ 3)))) *
        aB S y * ∑ z : Bp S, Real.exp (-(r * S.dF y.1 z.1)) * nrmB S f z) := by
  have hL1 : (1 : ℝ) ≤ S.L := by exact_mod_cast S.Lpos
  have hRM8 : 8 * (S.L : ℝ) ^ 2 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ) := by nlinarith
  have hρ : 0 ≤ ρ := by linarith
  set Sr := ∑ z : Bp S, Real.exp (-(r * S.dF y.1 z.1)) * nrmB S f z with hSr
  have hS0 : 0 ≤ Sr := Finset.sum_nonneg fun z _ => mul_nonneg (Real.exp_pos _).le (nrmB_nonneg _ _)
  have haBy := aB_pos S y
  set E1 := Real.exp (4 * ρ * (S.L : ℝ) ^ 3)
  set E2 := Real.exp (8 * r * (S.L : ℝ) ^ 3)
  have hE1 : 0 ≤ E1 := (Real.exp_pos _).le
  have hE2 : 0 ≤ E2 := (Real.exp_pos _).le
  -- the scales and the distances of the points near `y`
  have hscale : ∀ (z0 : Fine) (p : Bp S), Blocks.dinf z0 y.1 < S.L ^ S.toDomSeq.sc y.1 →
      Blocks.dinf z0 p.1 < S.L ^ S.toDomSeq.sc p.1 → aB S p ≤ (S.L : ℝ) ^ 2 * aB S y := by
    intro z0 p h1 h2
    have := (near_points hRM h1 h2).2.2
    simp only [aB]; rw [← pow_add]; exact pow_le_pow_right₀ hL1 (by omega)
  -- the decomposition of the source
  have hdec : T f = ∑ z : Bp S, T (blockPiece f z) := by
    conv_lhs => rw [← sum_blockPiece f]
    exact map_sum T _ _
  have hDdec : ∀ μ, Dd true V μ (T f) = ∑ z : Bp S, Dd true V μ (T (blockPiece f z)) := by
    intro μ
    rw [hdec]
    exact map_sum (DdL true V μ) _ _
  -- the bounds `A₀`, `A₁`, `A₂`
  have hA0 : ∀ x ∈ Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1, ‖T f x‖ ≤ cv * aB S y ^ 2 * Sr := by
    intro x hx
    refine (norm_le_nrmB _ y hx).trans ((hval f y).trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_right ?_ (nrmB_nonneg _ _)) (by positivity)))
    exact Real.exp_le_exp.2 (by nlinarith [S.dF_nonneg y.1 z.1])
  have hA1 : ∀ μ x, Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 →
      ‖Dfw 1 V μ (T f) x‖ ≤ cg * (S.L : ℝ) ^ 2 * E1 * aB S y * Sr := by
    intro μ x hx
    let w : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
    have hxw : x ∈ Blk S.toDomSeq (S.toDomSeq.sc w.1) w.1 := mem_blk_bc S x
    have hxw' : Blocks.dinf x w.1 < S.L ^ S.toDomSeq.sc w.1 := by exact_mod_cast SFBounds.dinf_lt_of_blk S hxw
    obtain ⟨hdyw, -, -⟩ := near_points hRM hx hxw'
    have hw := hscale x w hx hxw'
    change ‖Dd true V μ (T f) x‖ ≤ _
    refine (norm_le_nrmB _ w hxw).trans ?_
    rw [hDdec]
    refine (nrmB_sum_le _ _ w).trans ?_
    have hterm : ∀ z : Bp S, nrmB S (Dd true V μ (T (blockPiece f z))) w ≤
        cg * (S.L : ℝ) ^ 2 * E1 * aB S y * (Real.exp (-(r * S.dF y.1 z.1)) * nrmB S f z) := by
      intro z
      refine (hgrad μ (blockPiece f z) w z (fun x hx => blockPiece_of_not_mem f z hx) (nrmB S f z)
        (nrmB_nonneg _ _) (norm_blockPiece_le f z)).trans ?_
      have hsh := exp_shift (S := S) (ρ / 2) (by linarith) y.1 w.1 z.1
      have hE : Real.exp (ρ / 2 * S.dF y.1 w.1) ≤ E1 :=
        Real.exp_le_exp.2 (by nlinarith [S.dF_nonneg y.1 w.1])
      have hrz : Real.exp (-(ρ / 2 * S.dF y.1 z.1)) ≤ Real.exp (-(r * S.dF y.1 z.1)) :=
        Real.exp_le_exp.2 (by nlinarith [S.dF_nonneg y.1 z.1])
      have hexp : Real.exp (-(ρ / 2 * S.dF w.1 z.1)) ≤ E1 * Real.exp (-(r * S.dF y.1 z.1)) :=
        hsh.trans (mul_le_mul hE hrz (Real.exp_pos _).le hE1)
      have hn := nrmB_nonneg (S := S) f z
      calc cg * aB S w * Real.exp (-(ρ / 2 * S.dF w.1 z.1)) * nrmB S f z ≤
            cg * ((S.L : ℝ) ^ 2 * aB S y) * (E1 * Real.exp (-(r * S.dF y.1 z.1))) * nrmB S f z := by
            gcongr
        _ = _ := by ring
    refine (Finset.sum_le_sum fun z _ => hterm z).trans (le_of_eq ?_)
    rw [← Finset.mul_sum]
  have hA2 : ∀ p : Bp S, (∃ z, Blocks.dinf z y.1 < S.L ^ S.toDomSeq.sc y.1 ∧
      Blocks.dinf z p.1 < S.L ^ S.toDomSeq.sc p.1) → holderNorm S.L (S.toDomSeq.sc p.1) V β
        (fun μ x => ((determiningCutoff p x : ℝ) : ℂ) • Dfw 1 V μ (T f) x) ≤
        4 * ch * (S.L : ℝ) ^ 2 * E2 * aB S y * Sr := by
    rintro p ⟨z0, hz0y, hz0p⟩
    obtain ⟨hdyp, -, -⟩ := near_points hRM hz0y hz0p
    have hp := hscale z0 p hz0y hz0p
    refine (holderNorm_fin4_le _).trans ?_
    have hμ : ∀ μ : Fin 4, holderNorm S.L (S.toDomSeq.sc p.1) V β
        (fun (_ : Unit) x => ((determiningCutoff p x : ℝ) : ℂ) • Dfw 1 V μ (T f) x) ≤
        ch * (S.L : ℝ) ^ 2 * E2 * aB S y * Sr := by
      intro μ
      have e : (fun (_ : Unit) x => ((determiningCutoff p x : ℝ) : ℂ) • Dfw 1 V μ (T f) x) =
          fun (_ : Unit) x => ∑ z : Bp S,
            ((determiningCutoff p x : ℝ) : ℂ) • Dd true V μ (T (blockPiece f z)) x := by
        funext _ x
        change _ • Dd true V μ (T f) x = _
        rw [hDdec, Finset.sum_apply, Finset.smul_sum]
      rw [e]
      refine (SFBounds.holderNorm_sum_le S Finset.univ _).trans ?_
      have hterm : ∀ z : Bp S, holderNorm S.L (S.toDomSeq.sc p.1) V β
          (fun (_ : Unit) x => ((determiningCutoff p x : ℝ) : ℂ) • Dd true V μ (T (blockPiece f z)) x) ≤
          ch * (S.L : ℝ) ^ 2 * E2 * aB S y * (Real.exp (-(r * S.dF y.1 z.1)) * nrmB S f z) := by
        intro z
        refine (hhold μ (blockPiece f z) p z (fun x hx => blockPiece_far f z hx) (nrmB S f z)
          (nrmB_nonneg _ _) (norm_blockPiece_le f z)).trans ?_
        have hsh := exp_shift (S := S) r hr y.1 p.1 z.1
        have hE : Real.exp (r * S.dF y.1 p.1) ≤ E2 := Real.exp_le_exp.2 (by nlinarith [S.dF_nonneg y.1 p.1])
        have hexp : Real.exp (-(r * S.dF p.1 z.1)) ≤ E2 * Real.exp (-(r * S.dF y.1 z.1)) :=
          hsh.trans (mul_le_mul_of_nonneg_right hE (Real.exp_pos _).le)
        have hn := nrmB_nonneg (S := S) f z
        calc ch * aB S p * Real.exp (-(r * S.dF p.1 z.1)) * nrmB S f z ≤
              ch * ((S.L : ℝ) ^ 2 * aB S y) * (E2 * Real.exp (-(r * S.dF y.1 z.1))) * nrmB S f z := by
              gcongr
          _ = _ := by ring
      refine (Finset.sum_le_sum fun z _ => hterm z).trans (le_of_eq ?_)
      rw [← Finset.mul_sum]
    calc ∑ μ : Fin 4, holderNorm S.L (S.toDomSeq.sc p.1) V β
          (fun (_ : Unit) x => ((determiningCutoff p x : ℝ) : ℂ) • Dfw 1 V μ (T f) x) ≤
          ∑ _μ : Fin 4, ch * (S.L : ℝ) ^ 2 * E2 * aB S y * Sr := Finset.sum_le_sum fun μ _ => hμ μ
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hT := ball_transport hLT y hVT
  have h := fieldNorm_le hRM8 V hβ0 hβ1 y (T f) (A₀ := cv * aB S y ^ 2 * Sr)
    (A₁ := cg * (S.L : ℝ) ^ 2 * E1 * aB S y * Sr) (A₂ := 4 * ch * (S.L : ℝ) ^ 2 * E2 * aB S y * Sr)
    (Γ := 2 ^ 8) (by positivity) (by positivity) (by positivity) (by positivity) hA0 hA1 hA2 hT
  refine h.trans (le_of_eq ?_)
  field_simp
  ring

end CoreLean.WalkLocal
