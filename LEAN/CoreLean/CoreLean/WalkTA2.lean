module

public import CoreLean.WalkTA1
public import CoreLean.WalkFirstLocal
public import CoreLean.WalkScalarDirichletTransposeWalk

@[expose] public section

/-! # The input factor `h_□G'_□h_□D^*` of a transposed walk at a configuration with a frame of its cube

BALABAN_CORE.tex, l. 9826. The term `G'^T_ωD^*_{𝐔,μ}k` begins with `h_{□₀}G'_{□₀}h_{□₀}D^*_{𝐔,μ}k`; the difference is
taken at the sites where `h_{□₀}` does not vanish, whose bonds lie in `□̃₀⁵` (`near_of_close`), and `G'_{□₀}` is
determined by the configuration on the bonds of `□̃₀⁵` (`scalar_dirichlet_factor_local`). So at a configuration `U`
which agrees on these bonds with a configuration `V` carrying the frames of all the cubes, the factor is that at `V`,
and the block bound of `scalar_dirichlet_transpose_terminal_sup` at `V` holds at `U`. -/

namespace CoreLean.WalkLocal

open Lattices WalkBridge PartitionUnity SmallFieldBlocks SmallFieldDecay SFBounds CompressedInverse
open scoped Matrix.Norms.L2Operator

variable {N : ℕ} {S : SeqDom}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- The difference `D_{U,κ}` or `D^*_{U,κ}` at a site reads the configuration on the bond of its shift only. -/
lemma Dd_local_at (b : Bool) (U V : Config N (SequenceAverages.N0 S)) (κ : Fin 4)
    (f : Site (SequenceAverages.N0 S) → Mat) (x : Site (SequenceAverages.N0 S))
    (hf : U κ x = V κ x) (hb : U κ (x - unit _ κ) = V κ (x - unit _ κ)) : Dd b U κ f x = Dd b V κ f x := by
  cases b
  · change (1 : ℂ)⁻¹ • (Ad (U.val ⟨x, κ, false⟩) (f (x - unit _ κ)) - f x) =
      (1 : ℂ)⁻¹ • (Ad (V.val ⟨x, κ, false⟩) (f (x - unit _ κ)) - f x)
    simp only [Config.val, Bool.false_eq_true, ↓reduceIte, hb]
  · change (1 : ℂ)⁻¹ • (Ad (U κ x) (f (x + unit _ κ)) - f x) = (1 : ℂ)⁻¹ • (Ad (V κ x) (f (x + unit _ κ)) - f x)
    rw [hf]

variable (hM : 12 ≤ S.L ^ S.mM) (hR : 12 * S.L ≤ S.R)
variable {e m' : ℕ} (hme : m' + 1 ≤ e) (heM : e + 1 ≤ S.mM)
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD)

set_option quotPrecheck false in
local notation "Cube" => (WalkBridge.toScales S hM hR).Idx
local notation "Fine" => Site (SequenceAverages.N0 S)

/-- **The bonds of the differences at the support of a cutoff lie in `□̃⁵`.** -/
lemma cutoff_bonds_tcube (hM₃ : 3 ≤ S.mM) (q : Cube) {x : Fine} (hx : hWDir S hM hR hD q x ≠ 0)
    {p : Fine} (hp : Blocks.dinf p x ≤ 1) : p ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 := by
  have hqD : (toDomainsDirichlet S hM hR hD).InD q := by
    by_contra h
    exact hx (by simp [hWDir, Domains.hpu, h])
  have hqt := inD_of_inDdir S hM hR hD hqD
  have hh := dir_cutoff_ne_zero hM hR hD hx
  have hpow : (1 : ℝ) ≤ (S.L : ℝ) ^ (S.toDomSeq).sc x := one_le_pow₀ (by exact_mod_cast S.Lpos)
  have hd := near_of_close hM hR hqt hM₃ (y' := x) (x2 := x) (x' := x)
    (by rw [dinf_self'' S]; push_cast; positivity) (by rw [dinf_self'' S]; omega) hh (p := p)
    (by have : (Blocks.dinf p x : ℝ) ≤ 1 := by exact_mod_cast hp
        linarith)
  change dist (S.ef p) (cubeC hM hR (q := q)) ≤ ((5 : ℕ) + 1 : ℝ) * sM S q.1
  have := sM_pos (S := S) q.1
  push_cast
  linarith

variable [NeZero N]

/-- **The input factor at a configuration with a frame of its cube**: if `V` agrees with `U` on the bonds of `□̃⁵` and
carries the data of all the cubes, `h_□G'_□h_□D_{U,κ}f` (or `D^*`) is the same factor at `V`, so it has the block bound
of `scalar_dirichlet_transpose_terminal_sup`. -/
theorem input_factor_local (U V : Config N (SequenceAverages.N0 S))
    (hM₃ : 3 ≤ S.mM) (hm : 2 ≤ m') (he : 2 ≤ e) (hR₀ : 21 * S.L ≤ S.L ^ (e - m'))
    (hwide : WideDom S (S.ef ⁻¹' ΩD)) {α C₁ : ℝ} (hC₁ : 0 ≤ C₁)
    (hLip : ∀ a b, |PartitionUnity.prof a - PartitionUnity.prof b| ≤ C₁ * |a - b|)
    (q : Cube)
    (hUV : ∀ μ x, x ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 →
      x + unit _ μ ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 → U μ x = V μ x)
    (hData : RetainedScalarWalkData S hM hR hme heM hD V α)
    (b : Bool) (κ : Fin 4) (z : Bp S) (f : Fine → Mat)
    (hf : ∀ x, x ∉ Blk S.toDomSeq (S.toDomSeq.sc z.1) z.1 → f x = 0)
    {A : ℝ} (hA : 0 ≤ A) (hfA : ∀ x, ‖f x‖ ≤ A) :
    let H := hCDir (N := N) S hM hR hD q
    let G := cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD U q)
    let w := (H * G * H) (Dd b U κ f)
    ∀ y : Bp S, (y ∉ ptsB hM hR q → nrmB S w y = 0) ∧
      (y ∈ ptsB hM hR q → nrmB S w y ≤ Real.sqrt N * Cuw1 S S N (dsf0 S) α C₁ 0 *
        (S.L : ℝ) ^ S.toDomSeq.sc y.1 * Real.exp (-(7 / 8 * dsf0 S * S.dF y.1 z.1)) * A) := by
  intro H G w
  have hK := (scalar_dirichlet_factor_local hM hR hme heM hD U V hM₃ hm he hR₀ hwide q hUV).1
  have hHD : H (Dd b U κ f) = H (Dd b V κ f) := by
    funext x
    change (hWDir S hM hR hD q x : ℂ) • Dd b U κ f x = (hWDir S hM hR hD q x : ℂ) • Dd b V κ f x
    by_cases h0 : hWDir S hM hR hD q x = 0
    · rw [h0, Complex.ofReal_zero, zero_smul, zero_smul]
    · have hx := cutoff_bonds_tcube hM hR hD hM₃ q h0 (p := x) (by rw [dinf_self'' S]; omega)
      have hxp := cutoff_bonds_tcube hM hR hD hM₃ q h0 (dinf_add_unit x κ)
      have hxm := cutoff_bonds_tcube hM hR hD hM₃ q h0 (dinf_sub_unit x κ)
      rw [Dd_local_at b U V κ f x (hUV κ x hx hxp)
        (hUV κ (x - unit _ κ) hxm (by rw [sub_add_cancel]; exact hx))]
  have hw : w = (H * cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD V q) * H) (Dd b V κ f) := by
    change H (G (H (Dd b U κ f))) = H (cinv (piD (scalarCubeDir (S := S) hM hR hme heM hD q))
      (scalarCubeOp hM hR hme heM hD V q) (H (Dd b V κ f)))
    rw [hHD]
    exact congrArg (fun K : Module.End ℂ (Fine → Mat) => H (K (H (Dd b V κ f)))) hK
  rw [hw]
  exact scalar_dirichlet_transpose_terminal_sup hM hR hme heM hD V hM₃ hData.strength_nonneg (dsf0_pos S).le hC₁
    hLip (fun r hr => (hData.cubes r hr).2.2) b κ q z f hf hA hfA

end CoreLean.WalkLocal
