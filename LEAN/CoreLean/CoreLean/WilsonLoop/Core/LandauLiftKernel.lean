module

public import CoreLean.RetainedUnitCurrent
public import CoreLean.WilsonLoop.Core.LandauLiftMinimiser
public import CoreLean.WilsonLoop.Core.LevelDist

/-!
# The kernel of the derivative of the background field at the trivial configuration

The vertices of the current at `U = 1` are first derivatives along the linearisation `A₁ = DB_0(0)B`
of the background field in the field `B` of the top lattice (Supplement `S-prop:current-terms`(d)).
Here `A₁` and its curvature are bounded in the norm of the supremum in the units of the level, with
constants depending on `L` and `G` only. Since `L^{n+1}A₁` is the minimiser `H(1)` of the rows of
`B` (`eventually_dirichletHpi_layerRows_eq`), its kernel decays by `thm:landau-operators`(iii); the
weight `1 + |x - y|` in the sums over the top lattice gives the derivative of the symbols in the
momentum.

## Main statements

* `ZeroCouplingSetting.exists_eventually_norm_fderiv_landauLift_single_le`,
  `ZeroCouplingSetting.exists_eventually_norm_bondCurvature_fderiv_landauLift_single_le`: the
  exponential decay of the kernels of `B ↦ A₁` and `B ↦ ∂A₁`.
* `ZeroCouplingSetting.exists_eventually_sum_norm_fderiv_landauLift_single_le`,
  `ZeroCouplingSetting.exists_eventually_sum_norm_bondCurvature_fderiv_landauLift_single_le`: the
  sums of these kernels with the weight `1 + |x - y|`.
* `ZeroCouplingSetting.exists_eventually_norm_fderiv_landauLift_le`,
  `ZeroCouplingSetting.exists_eventually_norm_bondCurvature_fderiv_landauLift_le`: the bounds of
  `A₁` and `∂A₁` in the norm of the supremum.

## References

* Core `thm:landau-operators`(iii), `eq:minimiser-kernel`; Supplement `S-lem:top-taylor`(i),
  `S-prop:current-terms`(d).
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

open Lattices SequenceAverages SequenceIndex WalkLocal BlockFormDirichlet GaugeGroup Blocks
  SmallFieldBlocks SFBounds

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

open scoped Classical in
/-- **The columns of a minimiser on a full sequence at `U = 1`, with their differences** (Core
`thm:landau-operators`(iii), `eq:minimiser-kernel`): on a full sequence of the order `p`, where
every block has the side `L^p`, the bound of the kernel in the distance of the points in the units
of the level. The kernel bound is in the weighted distance of the centres of the blocks, which is at
least the distance of the points minus `1`. -/
theorem Lattices.SeqDom.IsFull.norm_add_norm_sub_single_le {S : SeqDom} {p : ℕ} (h : S.IsFull p)
    {H : (LBond S → Mat) →ₗ[ℂ] Form1 N (SequenceAverages.N0 S)} {δ B : ℝ} {Bβ : ℝ → ℝ}
    (hG : G.LieInput) (hδ : 0 ≤ δ) (hB : 0 ≤ B)
    (hH : RetainedLandauMinimiserKernelBounds (G := G) Set.univ RelativeAverage.oneC
      RelativeAverage.oneC H δ B Bβ)
    (c : LBond S) {Z : Mat} (hZ : Z ∈ G.lieC) (i κ : Fin 4) (x : Site (SequenceAverages.N0 S)) :
    ‖H (Pi.single c Z) i x‖ +
        (S.L : ℝ) ^ p * ‖H (Pi.single c Z) i (x + unit _ κ) - H (Pi.single c Z) i x‖ ≤
      B * Real.exp (δ / 2) *
        Real.exp (-(δ / 2) * (dinf x (LayerBump.initialFine S c) / (S.L : ℝ) ^ p)) * ‖Z‖ := by
  have hL : (0 : ℝ) < (S.L : ℝ) ^ p := pow_pos (Nat.cast_pos.2 S.Lpos) p
  have hac : 0 < c.ac := c.ac_pos
  let y : Bp S := ⟨bc S.toDomSeq x, bc_mem_detB S x⟩
  have hxy : x ∈ SmallFieldBlocks.Blk S.toDomSeq (S.toDomSeq.sc y.1) y.1 := by
    simp only [SmallFieldBlocks.Blk, mem_filter, mem_univ, true_and]
    exact (fiber_eq S.toDomSeq x x).1 rfl
  -- the weighted distance of the blocks is at least that of the points, up to `1`
  have hd : (dinf x (LayerBump.initialFine S c) : ℝ) / (S.L : ℝ) ^ p ≤
      1 + dB S y (layerInitialCenter c) := by
    have h0 := S.dF_ge_dinf (h.Ω_eq_empty_of_lt (Nat.lt_succ_self p)) y.1 (layerInitialCenter c).1
    have h1 := WalkFamilies.dinf_bc_le x
    have h2 := WalkFamilies.dinf_bc_le (LayerBump.initialFine S c)
    rw [h.sc_eq] at h1 h2
    have h3 := two_half_add_one S.L_odd p
    have h4' := (dinf_triangle x y.1 (LayerBump.initialFine S c)).trans
      (Nat.add_le_add_left (dinf_triangle y.1 (layerInitialCenter c).1 _) _)
    rw [dinf_comm (layerInitialCenter c).1] at h4'
    have h5 : dinf x (LayerBump.initialFine S c) ≤
        S.L ^ p + dinf y.1 (layerInitialCenter c).1 := by
      change dinf (LayerBump.initialFine S c) (layerInitialCenter c).1 ≤ _ at h2
      change dinf x y.1 ≤ _ at h1
      omega
    rw [div_le_iff₀ hL, add_mul, one_mul]
    rw [div_le_iff₀ hL] at h0
    refine le_trans (b := (S.L : ℝ) ^ p + dinf y.1 (layerInitialCenter c).1) ?_
      (by gcongr; exact h0)
    exact_mod_cast h5
  have h4 : (0 : ℝ) < c.ac ^ 4 := pow_pos hac 4
  have hmem : ((c.ac ^ 4 : ℝ) : ℂ) • Z ∈ G.lieC := by
    rw [← GaugeGroup.mem_lieCSubmodule hG] at hZ ⊢
    exact Submodule.smul_mem _ _ hZ
  have hK := (hH y ⟨c, trivial, trivial⟩ (((c.ac ^ 4 : ℝ) : ℂ) • Z) hmem).1 x hxy i κ true
  have hZ' : ((↑(c.ac ^ 4) : ℂ)⁻¹ • ((c.ac ^ 4 : ℝ) : ℂ) • Z) = Z := by
    rw [smul_smul, inv_mul_cancel₀ (by exact_mod_cast h4.ne'), one_smul]
  simp only [hZ'] at hK
  rw [vectorSignedDiff_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg h4.le] at hK
  have ha0 := a0_pos S
  have hD (W : Form1 N (SequenceAverages.N0 S)) :
      a0 S * aB S y * ‖signedDiff true (PairConcrete.aC S) RelativeAverage.oneC κ (W i) x‖ =
        (S.L : ℝ) ^ p * ‖W i (x + unit _ κ) - W i x‖ := by
    rw [aB, h.sc_eq]
    simp only [signedDiff, ite_true, Dfw, RelativeAverage.oneC, Ad_one, norm_smul, norm_inv]
    rw [show ‖PairConcrete.aC S‖ = a0 S from
      (Complex.norm_real _).trans (Real.norm_of_nonneg ha0.le)]
    field_simp
  rw [hD] at hK
  refine hK.trans ?_
  rw [show B * c.ac⁻¹ ^ 4 * Real.exp (-(δ / 2 * dB S y (layerInitialCenter c))) *
      (c.ac ^ 4 * ‖Z‖) = B * Real.exp (-(δ / 2 * dB S y (layerInitialCenter c))) * ‖Z‖ by
    field_simp, mul_assoc B (Real.exp _) (Real.exp _), ← Real.exp_add]
  gcongr
  nlinarith

namespace WilsonLoop

namespace DomainSeq

variable {hG : G.LieInput} {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} [NeZero R] {p : ℕ}

omit [NeZero N] in
open scoped Classical in
/-- **The rows of a field carried by one bond** are carried by the bond of the layer which it is. -/
theorem layerRows_single (D : DomainSeq S e he R) (hp : p ≤ S.k) (c : Fin 4 × Site (S.cellNum p))
    (hc : c ∈ D.layerBonds p hp) (X : LieSpace hG) :
    D.layerRows hG p (Pi.single c X) = Pi.single (D.toLBond hp c hc) (LieSpace.val X) := by
  funext c'
  by_cases h : c' = D.toLBond hp c hc
  · subst h
    rw [layerRows_apply, lieRows_toLBond, Pi.single_eq_same, Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h]
    by_cases hs : c'.scale = p
    · subst hs
      rw [layerRows_apply_of_scale_eq _ rfl, Site.cast_rfl, Pi.single_eq_of_ne, map_zero]
      rintro rfl
      exact h (Subtype.ext (Prod.ext rfl (Prod.ext (D.emb_centre_lbondSite c').symm rfl)))
    · exact layerRows_apply_of_scale_ne _ hs

end DomainSeq

namespace ZeroCouplingSetting

variable [CompactSpace G.carrier] {L : ℕ}

local notation "h𝔤" => G.lieInput_of_compactSpace

/-- The columns of `A = L^{n+1} DB_0(0)`, with their differences. -/
private theorem exists_eventually_norm_add_norm_sub_fderiv_landauLift_single_le
    [ConnectedSpace G.carrier] :
    ∃ C ≥ (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ P in regime G L, ∀ n m : ℕ,
      ∀ (c : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1))) (X : LieSpace h𝔤)
        (i κ : Fin 4) (x : Site (P.chainScales n m).size)
        (A : Fin 4 × Site (P.chainScales n m).size → LieSpace h𝔤),
        A = ((L ^ (n + 1) : ℕ) : ℝ) • fderiv ℝ (P.landauLift n m) 0 (Pi.single c X) →
        ‖A (i, x)‖ + (L : ℝ) ^ (n + 1) * ‖A (i, x + unit _ κ) - A (i, x)‖ ≤
          C * Real.exp (-δ * (P.chainScales n m).levelDist (n + 1)
            ((P.succ_le_chainScales_k m (Fin.last n)).trans (Nat.le_add_left _ _)) x c.2) *
              ‖X‖ := by
  classical
  obtain ⟨K, hK⟩ := exists_eventually_holdsAt_chainTorus_one (G := G) (L := L)
  refine ⟨K.B * Real.exp (K.δ / 2) * √N, by have := K.B_nonneg; positivity, K.δ / 2,
    half_pos K.δ_pos, ?_⟩
  filter_upwards [hK, eventually_dirichletHpi_layerRows_eq (G := G) (L := L)]
    with P hK hH n m c X i κ x A hA
  set D := P.chainTorus n m
  have hk : n + 1 ≤ (P.chainScales n m).k := P.succ_le_chainScales_k m (Fin.last n)
  have hF : D.toSeqDom.IsFull (n + 1) := DomainSeq.isFull_toSeqDom_torus _
  have hc := D.mem_layerBonds_of_isFull hF hk c
  have h := hF.norm_add_norm_sub_single_le h𝔤 K.δ_pos.le K.B_nonneg
    (hK n m).minimiserKernelBounds_dirichletHpi_oneC
    (D.toLBond hk c hc) (GaugeGroup.lie_subset_lieC (LieSpace.val_mem X)) i κ (x.cast D.size_eq_N0)
  have hHA := (hH n m (Pi.single c X)).trans
    (congrArg (fun A ↦ valForm h𝔤 (formCast (LieSpace h𝔤) D.size_eq_N0 A)) hA.symm)
  rw [D.layerRows_single hk c hc] at hHA
  rw [hHA] at h
  have hx (y : Site (P.chainScales n m).size) :
      valForm h𝔤 (formCast (LieSpace h𝔤) D.size_eq_N0 A) i (y.cast D.size_eq_N0) =
        LieSpace.val (A (i, y)) := by
    rw [valForm_apply, formCast_apply, Site.cast_cast, Site.cast_rfl]
  have hι : LayerBump.initialFine D.toSeqDom (D.toLBond hk c hc) =
      ((P.chainScales n m).levelEmbedding (n + 1) (hk.trans (Nat.le_add_left _ _)) c.2).cast
        D.size_eq_N0 :=
    (D.initialFine_eq_cast_levelEmbedding _).trans
      (congrArg (fun y ↦ Site.cast D.size_eq_N0 ((P.chainScales n m).levelEmbedding (n + 1)
        (hk.trans (Nat.le_add_left _ _)) y)) (D.lbondSite_toLBond hk c hc))
  rw [hι, dinf_cast, ← Site.cast_add_unit, hx, hx, ← map_sub, show D.toSeqDom.L = L from rfl,
    show (dinf x _ : ℝ) / (L : ℝ) ^ (n + 1) = (P.chainScales n m).levelDist (n + 1)
      (hk.trans (Nat.le_add_left _ _)) x c.2 from rfl] at h
  have hle (Y : LieSpace h𝔤) : ‖Y‖ ≤ ‖LieSpace.val Y‖ := by
    rw [LieSpace.norm_eq_hs]
    exact hs_le_opNorm (NeZero.pos N) _
  calc _ ≤ _ := add_le_add (hle _) (mul_le_mul_of_nonneg_left (hle _) (by positivity))
    _ ≤ _ := h
    _ ≤ K.B * Real.exp (K.δ / 2) * Real.exp (-(K.δ / 2) * _) * (√N * ‖X‖) := by
      have := K.B_nonneg
      gcongr
      exact LieSpace.norm_val_le X
    _ = _ := by ring

/-- **The kernel of the derivative of the lift decays exponentially** (Core
`thm:landau-operators`(iii) at `U = 1`; Supplement `S-lem:top-taylor`(i)): there are `C` and
`δ > 0`, depending on `L` and `G` only, such that in the regime, on every torus of the chain, for a
bond `c` of `T^{(n+1)}` and a fine bond `b`, `L^{n+1}|(DB_0(0) δ_c X)(b)| ≤ C e^{-δt}|X|`, `t` the
distance of `b` from `c` in the units of the level. -/
theorem exists_eventually_norm_fderiv_landauLift_single_le [ConnectedSpace G.carrier] :
    ∃ C ≥ (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ P in regime G L, ∀ n m : ℕ,
      ∀ (c : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1))) (X : LieSpace h𝔤)
        (b : Fin 4 × Site (P.chainScales n m).size),
        (L : ℝ) ^ (n + 1) * ‖(fderiv ℝ (P.landauLift n m) 0 (Pi.single c X) :
          Fin 4 × Site (P.chainScales n m).size → LieSpace h𝔤) b‖ ≤
          C * Real.exp (-δ * (P.chainScales n m).levelDist (n + 1)
            ((P.succ_le_chainScales_k m (Fin.last n)).trans (Nat.le_add_left _ _)) b.2 c.2) *
              ‖X‖ := by
  obtain ⟨C, hC, δ, hδ, h⟩ :=
    exists_eventually_norm_add_norm_sub_fderiv_landauLift_single_le (G := G) (L := L)
  refine ⟨C, hC, δ, hδ, ?_⟩
  filter_upwards [h] with P hP n m c X b
  refine le_trans ?_ (hP n m c X b.1 0 b.2 _ rfl)
  refine le_add_of_le_of_nonneg (le_of_eq ?_) (by positivity)
  rw [Pi.smul_apply, norm_smul, Real.norm_natCast]
  push_cast
  rfl

/-- **The kernel of the curvature of the derivative of the lift decays exponentially** (Core
`thm:landau-operators`(iii) at `U = 1`, the first differences), as
`exists_eventually_norm_fderiv_landauLift_single_le`, with one more power of `L^{n+1}` since a
difference on the fine lattice is `L^{-(n+1)}` times one in the units of the level. -/
theorem exists_eventually_norm_bondCurvature_fderiv_landauLift_single_le
    [ConnectedSpace G.carrier] :
    ∃ C ≥ (0 : ℝ), ∃ δ > (0 : ℝ), ∀ᶠ P in regime G L, ∀ n m : ℕ,
      ∀ (c : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1))) (X : LieSpace h𝔤)
        (μ ν : Fin 4) (x : Site (P.chainScales n m).size),
        (L : ℝ) ^ (2 * (n + 1)) * ‖bondCurvature (fderiv ℝ (P.landauLift n m) 0 (Pi.single c X) :
          Fin 4 × Site (P.chainScales n m).size → LieSpace h𝔤) μ ν x‖ ≤
          C * Real.exp (-δ * (P.chainScales n m).levelDist (n + 1)
            ((P.succ_le_chainScales_k m (Fin.last n)).trans (Nat.le_add_left _ _)) x c.2) *
              ‖X‖ := by
  obtain ⟨C, hC, δ, hδ, h⟩ :=
    exists_eventually_norm_add_norm_sub_fderiv_landauLift_single_le (G := G) (L := L)
  refine ⟨2 * C, by positivity, δ, hδ, ?_⟩
  filter_upwards [h] with P hP n m c X μ ν x
  suffices ∀ A : Fin 4 × Site (P.chainScales n m).size → LieSpace h𝔤,
      A = fderiv ℝ (P.landauLift n m) 0 (Pi.single c X) →
        (L : ℝ) ^ (2 * (n + 1)) * ‖bondCurvature A μ ν x‖ ≤ _ from this _ rfl
  intro A hA
  have hP' := fun i κ ↦ hP n m c X i κ x (((L ^ (n + 1) : ℕ) : ℝ) • A) (congrArg _ hA)
  rw [mul_assoc 2, mul_assoc 2]
  generalize C * Real.exp (-δ * (P.chainScales n m).levelDist (n + 1) _ x c.2) * ‖X‖ = r at hP' ⊢
  have hd (i κ : Fin 4) : (L : ℝ) ^ (2 * (n + 1)) * ‖A (i, x + unit _ κ) - A (i, x)‖ ≤ r := by
    refine le_trans (le_add_of_nonneg_of_le (norm_nonneg _) (le_of_eq ?_)) (hP' i κ)
    rw [Pi.smul_apply, Pi.smul_apply, ← smul_sub, norm_smul, Real.norm_natCast]
    push_cast
    ring
  rw [bondCurvature_apply]
  calc _ ≤ (L : ℝ) ^ (2 * (n + 1)) * ‖A (ν, x + unit _ μ) - A (ν, x)‖ +
        (L : ℝ) ^ (2 * (n + 1)) * ‖A (μ, x + unit _ ν) - A (μ, x)‖ := by
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (norm_sub_le _ _) (by positivity)
    _ ≤ _ := (add_le_add (hd ν μ) (hd μ ν)).trans_eq (two_mul r).symm

/-- The weighted sums of columns with exponential decay
(`Scales.sum_one_add_levelDist_mul_exp_le`). -/
private theorem sum_one_add_levelDist_mul_le (P : ZeroCouplingSetting G L) {n m : ℕ} {C δ : ℝ}
    (hC : 0 ≤ C) (hδ : 0 < δ) (x : Site (P.chainScales n m).size)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤)
    {f : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → ℝ}
    (hf : ∀ c, f c ≤ C * Real.exp (-δ * (P.chainScales n m).levelDist (n + 1)
      ((P.succ_le_chainScales_k m (Fin.last n)).trans (Nat.le_add_left _ _)) x c.2) * ‖B c‖) :
    ∑ c, (1 + (P.chainScales n m).levelDist (n + 1)
      ((P.succ_le_chainScales_k m (Fin.last n)).trans (Nat.le_add_left _ _)) x c.2) * f c ≤
      C * (8 * Real.exp δ * (expMoment 4 0 δ + expMoment 4 1 δ)) * ‖B‖ := by
  have hk : n + 1 ≤ (P.chainScales n m).mT + (P.chainScales n m).k :=
    (P.succ_le_chainScales_k m (Fin.last n)).trans (Nat.le_add_left _ _)
  have hs := (P.chainScales n m).sum_one_add_levelDist_mul_exp_le hk hδ x
  calc _ ≤ ∑ c : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)), C * ‖B‖ *
        ((1 + (P.chainScales n m).levelDist (n + 1) hk x c.2) *
          Real.exp (-δ * (P.chainScales n m).levelDist (n + 1) hk x c.2)) :=
        sum_le_sum fun c _ ↦ by
          have h0 := (P.chainScales n m).levelDist_nonneg hk x c.2
          refine (mul_le_mul_of_nonneg_left ((hf c).trans (mul_le_mul_of_nonneg_left
            (norm_le_pi_norm B c) (by positivity))) (add_nonneg zero_le_one h0)).trans_eq ?_
          ring
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left hs (by positivity)).trans_eq (by ring)

/-- **The derivative of the lift with the weight `1 + |x - y|`** (Supplement
`S-prop:current-terms`(d)): there is `C`, depending on `L` and `G` only, such that at every fine
bond `b` and for every field `B` of `T^{(n+1)}` the sum over the bonds `c` of
`(1 + t_c) L^{n+1}|(DB_0(0) δ_c B(c))(b)|` is at most `C sup|B|`, `t_c` the distance of `b` from `c`
in the units of the level. The weight bounds the derivative of the symbol in the momentum. -/
theorem exists_eventually_sum_norm_fderiv_landauLift_single_le [ConnectedSpace G.carrier] :
    ∃ C ≥ (0 : ℝ), ∀ᶠ P in regime G L, ∀ n m : ℕ,
      ∀ (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤)
        (b : Fin 4 × Site (P.chainScales n m).size),
        ∑ c, (1 + (P.chainScales n m).levelDist (n + 1)
          ((P.succ_le_chainScales_k m (Fin.last n)).trans (Nat.le_add_left _ _)) b.2 c.2) *
            ((L : ℝ) ^ (n + 1) * ‖(fderiv ℝ (P.landauLift n m) 0 (Pi.single c (B c)) :
              Fin 4 × Site (P.chainScales n m).size → LieSpace h𝔤) b‖) ≤ C * ‖B‖ := by
  obtain ⟨C, hC, δ, hδ, h⟩ :=
    exists_eventually_norm_fderiv_landauLift_single_le (G := G) (L := L)
  refine ⟨C * (8 * Real.exp δ * (expMoment 4 0 δ + expMoment 4 1 δ)), ?_, ?_⟩
  · have h0 := expMoment_nonneg (d := 4) 0 δ
    have h1 := expMoment_nonneg (d := 4) 1 δ
    positivity
  filter_upwards [h] with P hP n m B b
  exact P.sum_one_add_levelDist_mul_le hC hδ b.2 B fun c ↦ hP n m c (B c) b

/-- **The curvature of the derivative of the lift with the weight `1 + |x - y|`** (Supplement
`S-prop:current-terms`(d)), as `exists_eventually_sum_norm_fderiv_landauLift_single_le`. -/
theorem exists_eventually_sum_norm_bondCurvature_fderiv_landauLift_single_le
    [ConnectedSpace G.carrier] :
    ∃ C ≥ (0 : ℝ), ∀ᶠ P in regime G L, ∀ n m : ℕ,
      ∀ (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤)
        (μ ν : Fin 4) (x : Site (P.chainScales n m).size),
        ∑ c, (1 + (P.chainScales n m).levelDist (n + 1)
          ((P.succ_le_chainScales_k m (Fin.last n)).trans (Nat.le_add_left _ _)) x c.2) *
            ((L : ℝ) ^ (2 * (n + 1)) *
              ‖bondCurvature (fderiv ℝ (P.landauLift n m) 0 (Pi.single c (B c)) :
                Fin 4 × Site (P.chainScales n m).size → LieSpace h𝔤) μ ν x‖) ≤ C * ‖B‖ := by
  obtain ⟨C, hC, δ, hδ, h⟩ :=
    exists_eventually_norm_bondCurvature_fderiv_landauLift_single_le (G := G) (L := L)
  refine ⟨C * (8 * Real.exp δ * (expMoment 4 0 δ + expMoment 4 1 δ)), ?_, ?_⟩
  · have h0 := expMoment_nonneg (d := 4) 0 δ
    have h1 := expMoment_nonneg (d := 4) 1 δ
    positivity
  filter_upwards [h] with P hP n m B μ ν x
  exact P.sum_one_add_levelDist_mul_le hC hδ x B fun c ↦ hP n m c (B c) μ ν x

/-- A bound of the weighted sum of the columns bounds a value `F(DB)`, `F` additive. -/
private theorem mul_norm_le_of_sum_le (P : ZeroCouplingSetting G L) {n m : ℕ} {a r : ℝ}
    (ha : 0 ≤ a) (x : Site (P.chainScales n m).size)
    (D : (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) →L[ℝ]
      Fin 4 × Site (P.chainScales n m).size → LieSpace h𝔤)
    (F : (Fin 4 × Site (P.chainScales n m).size → LieSpace h𝔤) →+ LieSpace h𝔤)
    (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤)
    (h : ∑ c, (1 + (P.chainScales n m).levelDist (n + 1)
      ((P.succ_le_chainScales_k m (Fin.last n)).trans (Nat.le_add_left _ _)) x c.2) *
        (a * ‖F (D (Pi.single c (B c)))‖) ≤ r) :
    a * ‖F (D B)‖ ≤ r := by
  refine le_trans ?_ h
  have hB : F (D B) = ∑ c, F (D (Pi.single c (B c))) := by
    rw [← map_sum, ← map_sum, univ_sum_single]
  rw [hB]
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) ha).trans ?_
  rw [mul_sum]
  exact sum_le_sum fun c _ ↦ le_mul_of_one_le_left (by positivity)
    (le_add_of_nonneg_right ((P.chainScales n m).levelDist_nonneg _ x c.2))

/-- **The derivative of the lift is bounded in the norm of the supremum** (Supplement
`S-prop:current-terms`(d); Core `thm:landau-operators`(iii) at `U = 1`): the norm of
`L^{n+1} DB_0(0)` between the norms of the supremum is at most `C`, which depends on `L` and `G`
only. -/
theorem exists_eventually_norm_fderiv_landauLift_le [ConnectedSpace G.carrier] :
    ∃ C ≥ (0 : ℝ), ∀ᶠ P in regime G L, ∀ n m : ℕ,
      (L : ℝ) ^ (n + 1) * ‖fderiv ℝ (P.landauLift n m) 0‖ ≤ C := by
  obtain ⟨C, hC, h⟩ := exists_eventually_sum_norm_fderiv_landauLift_single_le (G := G) (L := L)
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with P hP n m
  have hL : (0 : ℝ) < L := Nat.cast_pos.2 (Nat.zero_lt_of_lt P.three_le_L)
  have hL' : (0 : ℝ) < (L : ℝ) ^ (n + 1) := by positivity
  suffices ∀ D : (Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤) →L[ℝ]
      Fin 4 × Site (P.chainScales n m).size → LieSpace h𝔤,
      (∀ B b, (L : ℝ) ^ (n + 1) * ‖D B b‖ ≤ C * ‖B‖) → (L : ℝ) ^ (n + 1) * ‖D‖ ≤ C from
    this _ fun B b ↦ P.mul_norm_le_of_sum_le hL'.le b.2 _ (Pi.evalAddMonoidHom _ b) B (hP n m B b)
  intro D hD
  rw [← le_div_iff₀' hL']
  refine D.opNorm_le_bound (by positivity) fun B ↦
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun b ↦ ?_
  rw [div_mul_eq_mul_div, le_div_iff₀' hL']
  exact hD B b

/-- **The curvature of the derivative of the lift is bounded in the norm of the supremum**
(Supplement `S-prop:current-terms`(d); Core `thm:landau-operators`(iii) at `U = 1`):
`L^{2(n+1)}|∂DB_0(0)B| ≤ C sup|B|`, with `C` depending on `L` and `G` only. -/
theorem exists_eventually_norm_bondCurvature_fderiv_landauLift_le [ConnectedSpace G.carrier] :
    ∃ C ≥ (0 : ℝ), ∀ᶠ P in regime G L, ∀ n m : ℕ,
      ∀ (B : Fin 4 × Site ((P.chainScales n m).cellNum (n + 1)) → LieSpace h𝔤)
        (μ ν : Fin 4) (x : Site (P.chainScales n m).size),
        (L : ℝ) ^ (2 * (n + 1)) * ‖bondCurvature (fderiv ℝ (P.landauLift n m) 0 B :
          Fin 4 × Site (P.chainScales n m).size → LieSpace h𝔤) μ ν x‖ ≤ C * ‖B‖ := by
  obtain ⟨C, hC, h⟩ :=
    exists_eventually_sum_norm_bondCurvature_fderiv_landauLift_single_le (G := G) (L := L)
  refine ⟨C, hC, ?_⟩
  filter_upwards [h] with P hP n m B μ ν x
  exact P.mul_norm_le_of_sum_le (by positivity) x _
    (AddMonoidHom.mk' (bondCurvature · μ ν x) fun A A' ↦ by rw [bondCurvature_add]; rfl) B
    (hP n m B μ ν x)

end ZeroCouplingSetting

end WilsonLoop

end CoreLean
