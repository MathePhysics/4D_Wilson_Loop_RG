import CoreLean.WilsonLoop.Core.AverageCovariance
import CoreLean.BlockHolonomiesII

/-!
# The domain of the average for fields with small plaquettes

This file proves the single-scale form of `lem:average-domain`(i) of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`, l.1054, with the remark after `def:average`, l.1053)
for the average `CoreLean.WilsonLoop.blockAverage`: if the plaquettes with corners in the two
blocks `B(c₋) ∪ B(c₊)` of a bond `c` satisfy `|U(∂p) - 1| ≤ α` with `√N · 4L² α ≤ r_G`, then
every loop of `c` lies in the ball of radius `r_G`, so that the average at `c` takes the first
branch of `eq:average`.  The proof is `lem:block-holonomies`(i), (ii)
(`CoreLean.BlockHolonomies.loop_close`): a loop is reduced to the trivial path by at most `4L²`
moves across such plaquettes.  References `l.N` are to lines of the Core.

It then proves the hypothesis `hO` of `CoreLean.WilsonLoop.cubeTest_eq_of_isMinimal` (the
constraint set lies in the domain `𝒪_W = avgDomainOn W j` of the averages it reads) at the scales
`j ≤ 1`, and reduces it at every scale to bounds on the plaquettes of the averages.

## Main results

* `CoreLean.WilsonLoop.avgLoopsIn_bond_of_plaqBound`: the loops of one bond lie in the ball.
* `CoreLean.WilsonLoop.avgLoopsIn_of_plaqDev_le`: if every plaquette is at most `α`, the field
  lies in `⋂_c 𝒪_c` (the first condition of `CoreLean.WilsonLoop.avgDomain`).
* `CoreLean.WilsonLoop.mem_fineAvgDomainOn_of_plaqDev_le`: if `W` is a union of cells of
  `T^{(j)}` and, for every `i < j`, the plaquettes of `M^i(U)` with corners (as centres) in `W`
  are at most `α_i` with `√N · 4L² α_i ≤ r_G`, then `U ∈ fineAvgDomainOn W j`.
* `CoreLean.WilsonLoop.extend_mem_fineAvgDomainOn_one`: **`hO` at the order `1`**: a field of
  `𝔘_W(α)`, `√N · 4L² α ≤ r_G`, continued by any background, lies in `fineAvgDomainOn W 1`.
* `CoreLean.WilsonLoop.cubeConstraintSet_subset_avgDomainOn_of_le_one`,
  `CoreLean.WilsonLoop.cubeTest_eq_of_isMinimal_of_le_one`: `hO` for the problem of a cube of
  `𝗌_j`, `j ≤ 1`, and the identification of the plaquette test with no hypothesis on the domain.

## What is not proved here: `hO` at the scales `j ≥ 2`

The orders `i > j` and the bonds across `∂W` are no longer asked (`fineAvgDomainOn`).  What
remains for `j ≥ 2` is the iteration: at a bond of `T^{(i+1)}`, `1 ≤ i < j`, with both ends in
`W`, the loops of the average of order `i + 1` lie in the ball if the plaquettes of `M^i(U)` in
the two blocks are small (`mem_fineAvgDomainOn_of_plaqDev_le`, hypothesis `hP`).  This is the
bound of the plaquettes of the average in terms of those of the field, `lem:average`(iv) (l.1046)
and `prop:relative-average-order`, used with `lem:average-domain` in the Core; it is not
formalised for `CoreLean.WilsonLoop.blockAverage`.  Precisely, `hO` at the scale `j` follows from
`hP`: for `1 ≤ i < j` and every plaquette `p` of `T^{(i)}` whose corners are centres in
`□^{∼4}`, `|M^i(U)(∂p) - 1| ≤ α_i` with `√N · 4L² α_i ≤ r_G`, for every
`U ∈ 𝔘_W(a^v_0) ∩ 𝔙_W(V_□)` continued by `Q^{s*}_j V_j`.
-/

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

variable {N : ℕ} {G : GaugeGroup N} {n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

open LatticePaths BlockPaths BlockHolonomies AverageHolo

/-- **`lem:average-domain`(i), the loops**: for an odd `L`, if the plaquettes of a gauge field with
corners in the two blocks of the bond `c` from `L y` in the direction `μ` are at most `α ≥ 0`, and
`√N · 4L² α ≤ r`, then every loop of `c` lies in the ball of radius `r`. -/
theorem avgLoopsIn_bond_of_plaqBound {L : ℕ} [NeZero (L * n)] (hL : Odd L) (V : GField G (L * n))
    {r α : ℝ} (hα : 0 ≤ α) (hsmall : Real.sqrt N * (4 * (L : ℝ) ^ 2 * α) ≤ r) (μ : Fin 4)
    (y : Site n)
    (hP : PlaqBoundHS V.toConfig (RegB (scaleSite L y) (L / 2) ∪
      RegB (ofs (scaleSite L y) (Pi.single μ (L : ℤ))) (L / 2)) α) :
    ∀ x Γ Γ', Average.InBall r (V.toConfig.hol (lpathZ (scaleSite L y) μ (L : ℤ)
      (offP (L / 2)) (ordG (L / 2)) x Γ Γ')) := by
  obtain ⟨h, rfl⟩ := hL
  have hU : V.toConfig.IsGaugeField := fun μ x ↦ G.unitary _ (V μ x).2
  generalize hk : (2 * h + 1) / 2 = k at hP ⊢
  obtain rfl : k = h := by omega
  intro x Γ Γ'
  have h2 := (loop_close hU hα _ μ hP x Γ Γ').2
  push_cast at hsmall
  exact h2.trans hsmall

/-- **`lem:average-domain`(i) on the whole lattice**: if every plaquette of a gauge field satisfies
`|V(∂p) - 1| ≤ α` with `√N · 4L² α ≤ r`, the loops of every bond lie in the ball of radius `r`, so
that every average takes the first branch of `eq:average`. -/
theorem avgLoopsIn_of_plaqDev_le {L : ℕ} [NeZero (L * n)] (hL : Odd L) (V : GField G (L * n))
    {r α : ℝ} (hα : 0 ≤ α) (hsmall : Real.sqrt N * (4 * (L : ℝ) ^ 2 * α) ≤ r)
    (hV : ∀ p, (plaqDev V p : ℝ) ≤ α) : V.toConfig.AvgLoopsIn r L :=
  fun μ y ↦ avgLoopsIn_bond_of_plaqBound hL V hα hsmall μ y fun ν ρ x _ ↦ hV (x, ν, ρ)

/-! ### The domain read on a support, from bounds on the plaquettes of the averages -/

/-- The deviation of a plaquette of a transported field is that of the transported plaquette. -/
theorem plaqDev_cast {n' : ℕ} [NeZero n] (h : n = n') (V : GField G n)
    (p : Site n' × Fin 4 × Fin 4) :
    plaqDev (V.cast h) p = plaqDev V ((fun σ ↦ ((p.1 σ).val : ZMod n)), p.2) := by
  subst h
  simp only [GField.cast_rfl, ZMod.natCast_zmod_val]

/-- The sites of the blocks `B(c₋) ∪ B(c₊)` in the form of `CoreLean.BlockHolonomies.RegB` lie in
the two blocks of the bond. -/
theorem blockPair_of_mem_regB {L p : ℕ} (hL : Odd L) [NeZero p] [NeZero (L * p)]
    (hn : 2 * L + 2 ≤ L * p) {μ : Fin 4} {y : Site p} {z : Site (L * p)}
    (hz : z ∈ RegB (scaleSite L y) (L / 2) ∪
      RegB (ofs (scaleSite L y) (Pi.single μ (L : ℤ))) (L / 2)) :
    blockPair L μ y z := by
  obtain ⟨h, rfl⟩ := hL
  have hh : (2 * h + 1) / 2 = h := by omega
  have hn2 : 4 * h + 2 ≤ (2 * h + 1) * p := by omega
  unfold blockPair
  rw [hh] at hz ⊢
  rcases hz with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
  · exact Or.inl (AxialReference.bm_ofs hn2 hv)
  · right
    rw [ofs_ofs]
    exact AxialReference.bp_ofs hn2 (AxialReference.inP_shift hv)

variable [CompactSpace G.carrier] {r : ℝ} (S : Scales) (hr : G.IsLogRadius r)

/-- **The domain read on a support from bounds on the plaquettes of the averages**
(`lem:average-domain`(i) at every order, l.1054): let `W` be a union of cells of `T^{(j)}`.  If,
for every order `i < j`, the plaquettes of `M^i(U)` whose corners are centres in `W` are at most
`α_i` with `√N · 4L² α_i ≤ r_G`, then `U ∈ fineAvgDomainOn W j`: at every bond of `T^{(i+1)}` with
both ends in `W`, the loops of the average of order `i + 1` lie in the ball.  The bounds on the
plaquettes of `M^i(U)` for `i ≥ 1` are those of `lem:average`(iv) and
`prop:relative-average-order`, which are not formalised; at the order `i = 0` they are the
regularity of `U` (`CoreLean.WilsonLoop.extend_mem_fineAvgDomainOn_one`). -/
theorem mem_fineAvgDomainOn_of_plaqDev_le {W : Finset (Site S.size)} {j : ℕ} (hj : j ≤ S.k)
    (hW : (S.cells j hj).IsUnion W) {V : GField G S.size} {α : ℕ → ℝ} (hα : ∀ i < j, 0 ≤ α i)
    (hsmall : ∀ i < j, Real.sqrt N * (4 * (S.L : ℝ) ^ 2 * α i) ≤ r)
    (hP : ∀ i (hi : i < j) (p : Site (S.cellNum i) × Fin 4 × Fin 4),
      DomainSeq.plaqCornerSites i (by omega) p ⊆ W →
        (plaqDev (fieldAverage S hr i (by omega) V) p : ℝ) ≤ α i) :
    V ∈ fineAvgDomainOn S hr W j hj := by
  intro i hi μ y hy hy'
  have hn := S.two_mul_L_add_two_le (by omega : i + 1 ≤ S.k)
  have h2 : S.L * S.cellNum (i + 1) = S.cellNum i := S.L_mul_cellNum_succ (by omega)
  refine avgLoopsIn_bond_of_plaqBound S.odd_L _ (hα i hi) (hsmall i hi) μ y fun ν ρ x hx ↦ ?_
  have hc : ∀ z, z ∈ RegB (scaleSite S.L y) (S.L / 2) ∪
      RegB (ofs (scaleSite S.L y) (Pi.single μ (S.L : ℤ))) (S.L / 2) →
      (S.cells i (by omega)).centre (fun σ ↦ ((z σ).val : ZMod (S.cellNum i))) ∈ W :=
    fun z hz ↦ S.centre_natCast_val_mem hj hW (by omega) hy hy'
      (blockPair_of_mem_regB S.odd_L hn hz)
  obtain ⟨h1, h2', h3, h4⟩ := hx
  change (plaqDev _ (x, ν, ρ) : ℝ) ≤ α i
  rw [plaqDev_cast h2.symm]
  refine hP i hi _ fun z hz ↦ ?_
  simp only [DomainSeq.plaqCornerSites, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with rfl | rfl | rfl | rfl
  · exact hc x h1
  · convert hc _ h2' using 2
    exact congrArg _ (natCast_val_add_unit h2 x ν).symm
  · convert hc _ h3 using 2
    exact congrArg _ (natCast_val_add_unit h2 x ρ).symm
  · convert hc _ h4 using 2
    refine congrArg _ ?_
    rw [natCast_val_add_unit h2, natCast_val_add_unit h2]
    rfl

omit [CompactSpace G.carrier] in
/-- The plaquettes of a regular field with corners in `W`, of either orientation, are at most
`α` (`def:regular-fields`(i) at the order `0`, `Ω₀ = 𝕋`). -/
theorem plaqDev_extend_le_of_mem_regularFields {e : ℕ} {he : e ≤ S.mT} {R : ℕ}
    (D : DomainSeq S e he R) {W : Finset (Site S.size)} (hG : G.LieInput) {α : ℝ} (hα : 0 ≤ α)
    {U : SupportField G W} (hU : U ∈ regularFields D W hG α) (B : GField G S.size)
    {x : Site S.size} {ν ρ : Fin 4} (hx : plaqCorners x ν ρ ⊆ W) :
    (plaqDev (U.extend B) (x, ν, ρ) : ℝ) ≤ α := by
  have key : ∀ ν ρ, ν < ρ → plaqCorners x ν ρ ⊆ W →
      (plaqDev (U.extend B) (x, ν, ρ) : ℝ) ≤ α := by
    intro ν ρ hlt hc
    have hp : (x, ν, ρ) ∈ plaquettesIn (W ∩ D.Ω 0) :=
      mem_plaquettesIn.2 ⟨hlt, by rw [D.Ω_zero, Finset.inter_univ]; exact hc⟩
    have := hU.1 0 (Nat.zero_le _) _ hp
    rw [div_self (S.spacing_pos 0).ne', one_pow, mul_one] at this
    simp only [coe_plaqDev] at this ⊢
    rw [SupportField.plaq_extend_congr B 1 U (mem_plaquettesIn.2 ⟨hlt, hc⟩)]
    exact this
  rcases lt_trichotomy ν ρ with h | rfl | h
  · exact key ν ρ h hx
  · simp only [coe_plaqDev, plaq_self, Units.val_one, sub_self, RegularAverages.hs_zero']
    exact hα
  · rw [plaqCorners_comm] at hx
    have := key ρ ν h hx
    simp only [coe_plaqDev] at this ⊢
    rw [plaq_swap, hs_inv_sub_one (W := plaq (U.extend B).toConfig ρ ν x)
      (G.unitary _ ((U.extend B).hol_mem _))]
    exact this

/-- The centre of a point of `T^{(0)}` is the point. -/
theorem Scales.centre_cells_zero (z : Site (S.cellNum 0)) :
    (S.cells 0 (Nat.zero_le _)).centre z = fun σ ↦ ((z σ).val : ZMod S.size) := by
  funext σ
  simp only [CubeGrid.centre, Scales.cells, blockCtr, Scales.grid_side, pow_zero, one_mul]
  rfl

/-- **`hO` at the order `1`** (`lem:average-domain`(i), l.1054, with `def:regular-fields`(i)):
let `W` be a union of cells of `T^{(1)}`.  A field `U ∈ 𝔘_W(α)` with `√N · 4L² α ≤ r_G`,
continued off `W` by any background, lies in the domain of the averages of order `1` at the bonds
of `T^{(1)}` with both ends in `W`.  With `CoreLean.WilsonLoop.mem_fineAvgDomainOn_of_plaqDev_le`
the orders `i ≥ 2` need the bound on the plaquettes of `M^{i-1}(U)` (`lem:average`(iv)). -/
theorem extend_mem_fineAvgDomainOn_one {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R)
    {W : Finset (Site S.size)} (h1 : 1 ≤ S.k) (hW : (S.cells 1 h1).IsUnion W) (hG : G.LieInput)
    {α : ℝ} (hα : 0 ≤ α) (hsmall : Real.sqrt N * (4 * (S.L : ℝ) ^ 2 * α) ≤ r)
    {U : SupportField G W} (hU : U ∈ regularFields D W hG α) (B : GField G S.size) :
    U.extend B ∈ fineAvgDomainOn S hr W 1 h1 := by
  refine mem_fineAvgDomainOn_of_plaqDev_le S hr h1 hW (α := fun _ ↦ α) (fun _ _ ↦ hα)
    (fun _ _ ↦ hsmall) fun i hi p hp ↦ ?_
  obtain rfl : i = 0 := by omega
  have h0 : S.cellNum 0 = S.size := S.cellNum_zero
  change (plaqDev ((U.extend B).cast h0.symm) p : ℝ) ≤ α
  rw [plaqDev_cast h0.symm]
  refine plaqDev_extend_le_of_mem_regularFields S D hG hα hU B fun z hz ↦ ?_
  simp only [plaqCorners, Finset.mem_insert, Finset.mem_singleton] at hz
  have hp' := fun z (hz : z ∈ DomainSeq.plaqCornerSites 0 (Nat.zero_le _) p) ↦ hp hz
  simp only [DomainSeq.plaqCornerSites, Finset.mem_insert, Finset.mem_singleton,
    forall_eq_or_imp, forall_eq, S.centre_cells_zero] at hp'
  rcases hz with rfl | rfl | rfl | rfl
  · exact hp'.1
  · convert hp'.2.1 using 1
    exact (natCast_val_add_unit h0 _ _).symm.trans (S.centre_cells_zero _).symm
  · convert hp'.2.2.1 using 1
    exact (natCast_val_add_unit h0 _ _).symm.trans (S.centre_cells_zero _).symm
  · convert hp'.2.2.2 using 1
    refine Eq.trans ?_ (S.centre_cells_zero _).symm
    exact ((natCast_val_add_unit h0 _ _).trans
      (congrArg (· + unit S.size _) (natCast_val_add_unit h0 _ _))).symm

/-! ### The hypothesis `hO` for the problem of a cube at the scales `j ≤ 1` -/

section Cube

variable (C : CubeSystem) {eMc M₁ : ℕ} {heMc : eMc ≤ C.mT} {j : ℕ} {hj : j ≤ C.k}
  {c : (C.s j hj).Idx} {hG : G.LieInput} {a₀v : ℝ}

/-- **`hO` at the scales `j ≤ 1`**: if `√N · 4L² a^v_0 ≤ r_G`, the constraint set
`𝔘_W(a^v_0) ∩ 𝔙_W(V_□)` of a cube of `𝗌_j`, `j ≤ 1`, lies in the domain `𝒪_W` of the averages
it reads (`lem:average-domain`(i), l.1054).  For `j ≥ 2` the same follows from
`CoreLean.WilsonLoop.mem_fineAvgDomainOn_of_plaqDev_le` given the bounds on the plaquettes of the
averages `M^i(U)`, `1 ≤ i < j`, of `lem:average`(iv), which are not formalised. -/
theorem cubeConstraintSet_subset_avgDomainOn_of_le_one (hj1 : j ≤ 1) (ha : 0 ≤ a₀v)
    (hsmall : Real.sqrt N * (4 * (C.L : ℝ) ^ 2 * a₀v) ≤ r) (V : GField G (C.cellNum j)) :
    cubeConstraintSet C hr eMc M₁ heMc j hj c hG a₀v V ⊆
      avgDomainOn hr (cubeSupport C j hj c 4) j hj (cubeData C hr j hj V) := by
  intro U hU
  obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
  · exact fun i hi ↦ absurd hi (Nat.not_lt_zero i)
  · exact extend_mem_fineAvgDomainOn_one C.toScales hr _ hj (isUnion_cubeSupport C 1 hj c 4) hG
      ha hsmall hU.1 _

/-- **Identification with the test of the Core at the scales `j ≤ 1`, with no hypothesis on the
domain**: under `MinimalOrbit`, regular data and `√N · 4L² a^v_0 ≤ r_G`, `f_□(V_j) = φ(U)` for
every minimal field `U` (`CoreLean.WilsonLoop.cubeTest_eq_of_isMinimal`). -/
theorem cubeTest_eq_of_isMinimal_of_le_one {a₁v : ℝ} {β : Type*} [Zero β]
    {Q : SupportField G (cubeSupport C j hj c 4) → Form1 N C.size → β} {B₃ : ℝ}
    (H : MinimalOrbit hr (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4) hG Q a₀v a₁v B₃)
    (hj1 : j ≤ 1) (ha : 0 ≤ a₀v) (hsmall : Real.sqrt N * (4 * (C.L : ℝ) ^ 2 * a₀v) ≤ r)
    {V : GField G (C.cellNum j)} (hreg : IsRegularCubeData C hr eMc M₁ heMc j hj c a₁v V)
    {U : SupportField G (cubeSupport C j hj c 4)}
    (hU : IsMinimal hr (cubeSeq C eMc M₁ heMc j hj c) (cubeSupport C j hj c 4) hG a₀v
      (cubeData C hr j hj V) U) :
    cubeTest C hr eMc M₁ heMc j hj c hG a₀v a₁v V = cubeTestValue C j hj c U :=
  cubeTest_eq_of_isMinimal H hreg
    (cubeConstraintSet_subset_avgDomainOn_of_le_one hr C hj1 ha hsmall V) hU

end Cube

end WilsonLoop

end CoreLean
