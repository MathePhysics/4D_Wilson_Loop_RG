import CoreLean.WilsonLoop.Core.CubeTest

/-!
# The gauge covariance of the average and of the problem of a cube

This file proves the covariance of the average of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`) under gauge transformations, in the form in which
`CoreLean.WilsonLoop` defines it (the logarithm on the ball of radius `r_G`), and the consequences
for the variational problem of a cube (`lem:problem-covariance`, l.5592).  References `l.N` are to
lines of that file.

## The statements of the Core

* `lem:average`(iii) (l.1046): `M(U^u)(c) = u(c₋) M(U)(c) u(c₊)⁻¹` for a gauge transformation `u`
  of the fine lattice, the coarse sites being identified with the fine sites at the centres of
  their blocks; the loops of `c` are conjugated by `u(c₋)`, so that the domain `𝒪_c` is gauge
  invariant.  Iterated, `M^j(U^u) = M^j(U)^{u ∘ L^j}` with the restriction of `u` to `T^{(j)}`.
* `lem:problem-covariance` (l.5592): `U ↦ U^u` maps `𝔘 ∩ 𝔙(V)` onto `𝔘 ∩ 𝔙(V^u)` and preserves
  the action, the minimality and the criticality.

## Main results

* `CoreLean.Average.avg_covariant_of_conj`: `lem:average`(iii) for any domain and logarithm which
  are invariant, respectively covariant, under the conjugations by a subgroup (the statement
  `CoreLean.Average.avg_covariant` asks also the behaviour under inversion, which the ball of
  radius `r_G` has only for unitary matrices).
* `CoreLean.Average.inBall_conj`, `CoreLean.Average.logU_conj`: the ball and the logarithm of the
  Core are invariant, respectively covariant, under the conjugation by a unitary matrix.
* `CoreLean.Config.blockAverage_gauge`, `CoreLean.WilsonLoop.blockAverage_gauge`: the average is
  gauge covariant.
* `CoreLean.WilsonLoop.averagePow_gauge`, `CoreLean.WilsonLoop.fieldAverage_gauge`,
  `CoreLean.WilsonLoop.gauge_mem_avgDomain_iff`, `CoreLean.WilsonLoop.avgLoopsAt_gauge`,
  `CoreLean.WilsonLoop.gauge_mem_fineAvgDomainOn_iff`,
  `CoreLean.WilsonLoop.gauge_mem_layerAvgDomain_iff`: the iterated average is covariant, and its
  domains (the global `𝒪` and the domains `𝒪_W` read on a support) are gauge invariant.
* `CoreLean.WilsonLoop.straightExt_gauge`: `Q^{s*}_j(V^u) = (Q^{s*}_j V)^{ũ}`, `ũ(x) = u(y)` for
  `x ∈ B^j(y)`.
* `CoreLean.WilsonLoop.isRegularData_gauge_iff`, `CoreLean.WilsonLoop.gauge_mem_constraintSet_iff`,
  `CoreLean.WilsonLoop.isMinimal_gauge_iff`: `lem:problem-covariance` on a support (for the
  minimal fields; the critical fields are defined with an abstract operator `Q` and are not
  treated here).
* `CoreLean.WilsonLoop.cubeData_gauge`, `CoreLean.WilsonLoop.mk_gauge_mem_cubeGraph_iff`: the data
  and the graph of the problem of a cube are covariant.
* `CoreLean.WilsonLoop.cubeTest_gauge`: **the plaquette test is gauge invariant**,
  `f_□(V_j^u) = f_□(V_j)`, for a connected group (the hypothesis of
  `CoreLean.WilsonLoop.gauge_mem_regularFields`, the remark after `def:regular-fields`, l.4623).
-/

open Matrix

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-! ### The covariance of the average for a conjugation invariant domain -/

namespace Average

variable {ι : Type*} [Fintype ι] {P P' : ι → Type*} [∀ x, Fintype (P x)] [∀ x, Fintype (P' x)]

/-- **`lem:average`(iii)** for a domain `inN` invariant under the conjugations by a subgroup `S`
and a logarithm covariant under them on `inN`: `M(U^u)(c) = u(c₋) M(U)(c) u(c₊)⁻¹` for a gauge
transformation with `u(c₋) ∈ S`.  Unlike `CoreLean.Average.avg_covariant` this does not ask the
behaviour under inversion. -/
theorem avg_covariant_of_conj {S : Subgroup GLN} {inN : GLN → Prop} {log : GLN → Mat}
    (hN : ∀ g ∈ S, ∀ W, inN (g * W * g⁻¹) ↔ inN W)
    (hlog : ∀ g ∈ S, ∀ W, inN W → log (g * W * g⁻¹) = Ad g (log W))
    (g : ∀ x, P x → GLN) (h : ι → GLN) (g' : ∀ x, P' x → GLN) (k : GLN) (um up : GLN)
    (hum : um ∈ S) (ux ux' : ι → GLN) :
    avg inN log (fun x Γ ↦ um * g x Γ * (ux x)⁻¹) (fun x ↦ ux x * h x * (ux' x)⁻¹)
        (fun x Γ' ↦ up * g' x Γ' * (ux' x)⁻¹) (um * k * up⁻¹) =
      um * avg inN log g h g' k * up⁻¹ := by
  have hloop : ∀ x Γ Γ', loop (fun x Γ ↦ um * g x Γ * (ux x)⁻¹) (fun x ↦ ux x * h x * (ux' x)⁻¹)
      (fun x Γ' ↦ up * g' x Γ' * (ux' x)⁻¹) (um * k * up⁻¹) x Γ Γ' =
      um * loop g h g' k x Γ Γ' * um⁻¹ := fun x Γ Γ' ↦ by
    unfold loop; group
  have hc : (∀ x Γ Γ', inN (loop (fun x Γ ↦ um * g x Γ * (ux x)⁻¹)
      (fun x ↦ ux x * h x * (ux' x)⁻¹) (fun x Γ' ↦ up * g' x Γ' * (ux' x)⁻¹) (um * k * up⁻¹)
        x Γ Γ')) ↔ ∀ x Γ Γ', inN (loop g h g' k x Γ Γ') :=
    forall_congr' fun x ↦ forall_congr' fun Γ ↦ forall_congr' fun Γ' ↦ by
      rw [hloop, hN um hum]
  unfold avg
  by_cases hin : ∀ x Γ Γ', inN (loop g h g' k x Γ Γ')
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (hc.2 hin)), ite_eq_left_of_eq_true _ _ (eq_true hin)]
    have hb : beta log (fun x Γ ↦ um * g x Γ * (ux x)⁻¹) (fun x ↦ ux x * h x * (ux' x)⁻¹)
        (fun x Γ' ↦ up * g' x Γ' * (ux' x)⁻¹) (um * k * up⁻¹) = Ad um (beta log g h g' k) := by
      unfold beta
      rw [Ad_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Ad_sum]
      refine Finset.sum_congr rfl fun Γ _ ↦ ?_
      rw [Ad_sum]
      refine Finset.sum_congr rfl fun Γ' _ ↦ ?_
      rw [hloop, hlog um hum _ (hin x Γ Γ'), Ad_smul, Ad_smul]
    rw [hb, ← Ad_smul, ← expU_conj]
    group
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt hc.1 hin)),
      ite_eq_right_of_eq_false _ _ (eq_false hin)]

/-- The ball `‖W - 1‖ ≤ r` is invariant under the conjugation by a unitary matrix
(`lem:average`(iii): "the loops are conjugated, so `𝒪_c` is gauge invariant"). -/
theorem inBall_conj {g : GLN} (hg : (g : Mat) ∈ unitaryGroup (Fin N) ℂ)
    (hg' : ((g⁻¹ : GLN) : Mat) ∈ unitaryGroup (Fin N) ℂ) (r : ℝ) (W : GLN) :
    InBall r (g * W * g⁻¹) ↔ InBall r W := by
  have e : ((g * W * g⁻¹ : GLN) : Mat) - 1 =
      (g : Mat) * (((W : Mat) - 1) * ((g⁻¹ : GLN) : Mat)) := by
    have hgg : (g : Mat) * ((g⁻¹ : GLN) : Mat) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, hgg, Units.val_mul, Units.val_mul,
      Matrix.mul_assoc]
  unfold InBall
  rw [e, CStarRing.norm_mem_unitary_mul _ hg, CStarRing.norm_mul_mem_unitary _ hg']

/-- The logarithm is covariant under conjugation: `log (g W g⁻¹) = Ad_g log W`
(`CoreLean.LogM_conj`). -/
theorem logU_conj (g W : GLN) : logU (g * W * g⁻¹) = Ad g (logU W) := by
  unfold logU
  rw [Units.val_mul, Units.val_mul, ← LogM_conj]
  rfl

/-- **`lem:average`(iii) for the average of the Core**, with the logarithm on the ball of radius
`r`, for a gauge transformation with values in a gauge group. -/
theorem avg_inBall_covariant {G : GaugeGroup N} (r : ℝ) (g : ∀ x, P x → GLN) (h : ι → GLN)
    (g' : ∀ x, P' x → GLN) (k : GLN) (um up : GLN) (hum : um ∈ G.carrier) (ux ux' : ι → GLN) :
    avg (InBall r) logU (fun x Γ ↦ um * g x Γ * (ux x)⁻¹) (fun x ↦ ux x * h x * (ux' x)⁻¹)
        (fun x Γ' ↦ up * g' x Γ' * (ux' x)⁻¹) (um * k * up⁻¹) =
      um * avg (InBall r) logU g h g' k * up⁻¹ :=
  avg_covariant_of_conj (S := G.carrier)
    (fun g hg W ↦ inBall_conj (G.unitary g hg) (G.unitary _ (G.carrier.inv_mem hg)) r W)
    (fun g _ W _ ↦ logU_conj g W) g h g' k um up hum ux ux'

end Average

/-! ### The average of a configuration -/

open LatticePaths RegularAverages AverageHolo BlockPaths

section Config

variable {n : ℕ}

/-- The image of the end `y + e_μ` of a coarse bond is `L` fine steps from the image of `y`. -/
theorem ofs_scaleSite_single [NeZero n] (L : ℕ) [NeZero (L * n)] (y : Site n) (μ : Fin 4) :
    ofs (WilsonLoop.scaleSite L y) (Pi.single μ (L : ℤ)) =
      WilsonLoop.scaleSite L (y + unit n μ) := by
  rw [ofs_single, WilsonLoop.scaleSite_add, WilsonLoop.scaleSite_unit, natCast_zsmul]

variable {L : ℕ} {G : GaugeGroup N}

/-- A gauge transformation multiplies the transport along a path of `def:block-paths` by its
values at the two ends of the path. -/
theorem hol_gauge_stair_offP [NeZero (L * n)] (U : Config N (L * n)) (u : Site (L * n) → GLN)
    (w : Site (L * n)) (x : Pts (L / 2)) (Γ : Ords (offP (L / 2) x)) :
    (U.gauge u).hol (stair w (offP (L / 2) x) (ordG (L / 2) x Γ) 0) =
      u w * U.hol (stair w (offP (L / 2) x) (ordG (L / 2) x Γ) 0) *
        (u (ofs w (offP (L / 2) x)))⁻¹ := by
  have hc := chain_endpt_stair w (offP (L / 2) x) (ordG (L / 2) x Γ) 0
  rw [ofs_zero, zero_add, offs_perm _ (ordG_perm _ x Γ)] at hc
  rw [hol_gauge U u _ w hc.1, hc.2]

/-- A gauge transformation multiplies the transport along a straight path of `L` bonds by its
values at the two ends of the path. -/
theorem hol_gauge_segZ_natCast [NeZero (L * n)] (U : Config N (L * n)) (u : Site (L * n) → GLN)
    (z : Site (L * n)) (μ : Fin 4) :
    (U.gauge u).hol (segZ μ z (L : ℤ)) =
      u z * U.hol (segZ μ z (L : ℤ)) * (u (ofs z (Pi.single μ (L : ℤ))))⁻¹ := by
  rw [hol_gauge U u _ z (chain_segZ μ z _), endpt_segZ, ofs_single]

/-- The loops of the average of a gauge transform are conjugated by the gauge transformation at
the initial point of the bond (`lem:average`(iii)). -/
theorem hol_lpathZ_gauge [NeZero (L * n)] (U : Config N (L * n)) (u : Site (L * n) → GLN)
    (c : Site (L * n)) (μ : Fin 4) (x : Pts (L / 2)) (Γ Γ' : Ords (offP (L / 2) x)) :
    (U.gauge u).hol (lpathZ c μ (L : ℤ) (offP (L / 2)) (ordG (L / 2)) x Γ Γ') =
      u c * U.hol (lpathZ c μ (L : ℤ) (offP (L / 2)) (ordG (L / 2)) x Γ Γ') * (u c)⁻¹ := by
  have e1 : ofs (ofs c (offP (L / 2) x)) (Pi.single μ (L : ℤ)) =
      ofs (ofs c (Pi.single μ (L : ℤ))) (offP (L / 2) x) := by
    rw [ofs_ofs, ofs_ofs, add_comm]
  rw [← loop_eq_holZ, ← loop_eq_holZ]
  simp only [Average.loop, hol_gauge_stair_offP, hol_gauge_segZ_natCast, e1]
  group

end Config

/-- **`lem:average`(iii)**: the average of a gauge transform is the gauge transform of the
average, `M(U^u)(c) = u(c₋) M(U)(c) u(c₊)⁻¹`, the coarse sites being the centres `L y` of their
blocks. -/
theorem Config.blockAverage_gauge {G : GaugeGroup N} {n : ℕ} [NeZero n] (r : ℝ) (L : ℕ)
    [NeZero (L * n)] (U : Config N (L * n)) (u : Site (L * n) → GLN) (hu : ∀ z, u z ∈ G.carrier)
    (μ : Fin 4) (y : Site n) :
    (U.gauge u).blockAverage r L μ y = u (WilsonLoop.scaleSite L y) * U.blockAverage r L μ y *
      (u (WilsonLoop.scaleSite L (y + unit n μ)))⁻¹ := by
  have e1 : ∀ x : Pts (L / 2), ofs (ofs (WilsonLoop.scaleSite L y) (offP (L / 2) x))
      (Pi.single μ (L : ℤ)) =
      ofs (ofs (WilsonLoop.scaleSite L y) (Pi.single μ (L : ℤ))) (offP (L / 2) x) := fun x ↦ by
    rw [ofs_ofs, ofs_ofs, add_comm]
  unfold Config.blockAverage avgG avgZ
  simp only [hol_gauge_stair_offP, hol_gauge_segZ_natCast, e1]
  rw [← ofs_scaleSite_single]
  exact Average.avg_inBall_covariant r _ _ _ _ _ _ (hu _) _ _

/-- The loops of the average of a gauge transform lie in the ball if and only if those of the
field do: `⋂_c 𝒪_c` is gauge invariant (`lem:average`(iii)). -/
theorem Config.avgLoopsIn_gauge {G : GaugeGroup N} {n : ℕ} (r : ℝ) (L : ℕ) [NeZero (L * n)]
    (U : Config N (L * n)) (u : Site (L * n) → GLN) (hu : ∀ z, u z ∈ G.carrier) :
    (U.gauge u).AvgLoopsIn r L ↔ U.AvgLoopsIn r L := by
  unfold Config.AvgLoopsIn
  refine forall_congr' fun μ ↦ forall_congr' fun y ↦ forall_congr' fun x ↦
    forall_congr' fun Γ ↦ forall_congr' fun Γ' ↦ ?_
  rw [hol_lpathZ_gauge]
  exact Average.inBall_conj (G.unitary _ (hu _)) (G.unitary _ (G.carrier.inv_mem (hu _))) r _

/-- The loops of one bond of the average of a gauge transform lie in the ball if and only if those
of the field do: `𝒪_c` is gauge invariant (`lem:average`(iii)). -/
theorem Config.avgLoopsAt_gauge {G : GaugeGroup N} {n : ℕ} (r : ℝ) (L : ℕ) [NeZero (L * n)]
    (U : Config N (L * n)) (u : Site (L * n) → GLN) (hu : ∀ z, u z ∈ G.carrier) (μ : Fin 4)
    (y : Site n) : (U.gauge u).AvgLoopsAt r L μ y ↔ U.AvgLoopsAt r L μ y := by
  unfold Config.AvgLoopsAt
  refine forall_congr' fun x ↦ forall_congr' fun Γ ↦ forall_congr' fun Γ' ↦ ?_
  rw [hol_lpathZ_gauge]
  exact Average.inBall_conj (G.unitary _ (hu _)) (G.unitary _ (G.carrier.inv_mem (hu _))) r _

namespace WilsonLoop

variable (G : GaugeGroup N) [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ)
  {n : ℕ} [NeZero n] [NeZero (L * n)]

/-- **`lem:average`(iii)** for the gauge fields with values in `G`:
`M(V^u) = M(V)^{u ∘ L}`, the gauge transformation of the coarse lattice being the restriction of
`u` to the centres `L y` of the blocks. -/
theorem blockAverage_gauge (V : GField G (L * n)) (u : Site (L * n) → G.carrier) :
    blockAverage G hr L (V.gauge u) = (blockAverage G hr L V).gauge (u ∘ scaleSite L) := by
  funext μ y
  exact Subtype.ext <| Config.blockAverage_gauge r L _ _ (fun z ↦ (u z).2) μ y

omit [CompactSpace G.carrier] [NeZero n] in
/-- The loops of the average of `V^u` lie in the ball if and only if those of `V` do. -/
theorem avgLoopsIn_gauge (V : GField G (L * n)) (u : Site (L * n) → G.carrier) :
    (V.gauge u).toConfig.AvgLoopsIn r L ↔ V.toConfig.AvgLoopsIn r L := by
  rw [GField.toConfig_gauge]
  exact Config.avgLoopsIn_gauge r L _ _ fun z ↦ (u z).2

omit [CompactSpace G.carrier] [NeZero n] in
/-- The loops of one bond of the average of `V^u` lie in the ball if and only if those of `V`
do. -/
theorem avgLoopsAt_gauge (V : GField G (L * n)) (u : Site (L * n) → G.carrier) (μ : Fin 4)
    (y : Site n) :
    (V.gauge u).toConfig.AvgLoopsAt r L μ y ↔ V.toConfig.AvgLoopsAt r L μ y := by
  rw [GField.toConfig_gauge]
  exact Config.avgLoopsAt_gauge r L _ _ (fun z ↦ (u z).2) μ y

/-! ### The iterated average -/

section Iterate

variable [NeZero L]

/-- The inclusion `y ↦ L^k y` of a lattice in the lattice `k` steps finer: a site is identified
with the fine site at the centre of its block of order `k`. -/
def coarseIncl : (k : ℕ) → Site n → Site (fineSize L n k)
  | 0 => id
  | k + 1 => fun y ↦ scaleSite L (coarseIncl k y)

omit [NeZero (L * n)] [NeZero L] in
/-- `coarseIncl L k y = L^k y`, coordinate by coordinate. -/
theorem coarseIncl_apply (k : ℕ) (y : Site n) (μ : Fin 4) :
    coarseIncl L k y μ = ((L ^ k * (y μ).val : ℕ) : ZMod (fineSize L n k)) := by
  induction k with
  | zero =>
    rw [pow_zero, one_mul]
    exact (ZMod.natCast_zmod_val (y μ)).symm
  | succ k ih =>
    change ((L * (coarseIncl L k y μ).val : ℕ) : ZMod (L * fineSize L n k)) =
      ((L ^ (k + 1) * (y μ).val : ℕ) : ZMod (L * fineSize L n k))
    rw [ih, ZMod.val_natCast, ← Nat.mul_mod_mul_left, ZMod.natCast_mod, pow_succ,
      mul_comm (L ^ k) L, mul_assoc]

omit [NeZero (L * n)] in
/-- **`lem:average`(iii) iterated**: `M^k(V^u) = M^k(V)^{u ∘ L^k}`. -/
theorem averagePow_gauge (k : ℕ) (V : GField G (fineSize L n k))
    (u : Site (fineSize L n k) → G.carrier) :
    averagePow G hr L k (V.gauge u) = (averagePow G hr L k V).gauge (u ∘ coarseIncl L k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [averagePow_succ, averagePow_succ]
    exact (congrArg (averagePow G hr L k)
      (blockAverage_gauge G hr L (n := fineSize L n k) V u)).trans (ih _ _)

omit [NeZero (L * n)] in
/-- The domain `𝒪` of the iterated average is gauge invariant. -/
theorem gauge_mem_avgDomain_iff (k : ℕ) (V : GField G (fineSize L n k))
    (u : Site (fineSize L n k) → G.carrier) :
    V.gauge u ∈ avgDomain hr L k ↔ V ∈ avgDomain hr L k := by
  induction k with
  | zero => exact Iff.rfl
  | succ k ih =>
    exact and_congr (avgLoopsIn_gauge G L (n := fineSize L n k) V u)
      ((congrArg (· ∈ avgDomain hr L k)
        (blockAverage_gauge G hr L (n := fineSize L n k) V u)).to_iff.trans (ih _ _))

end Iterate

end WilsonLoop

namespace WilsonLoop

/-! ### The averages from the fine lattice -/

namespace GField

variable {G : GaugeGroup N} {n n' : ℕ} [NeZero n]

/-- Transporting a gauge transform along an equality of sizes. -/
theorem cast_gauge (h : n = n') (V : GField G n) (u : Site n → G.carrier) :
    (V.gauge u).cast h = (V.cast h).gauge fun x ↦ u fun μ ↦ ((x μ).val : ZMod n) := by
  subst h
  refine congrArg V.gauge (funext fun x ↦ congrArg u (funext fun μ ↦ ?_))
  exact (ZMod.natCast_zmod_val (x μ)).symm

end GField

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (S : Scales) (hr : G.IsLogRadius r)

/-- **`lem:average`(iii) for the averages of the fine lattice**: `M^j(V^u) = M^j(V)^{u_j}`, where
`u_j(y) = u(y)` at the centre `y ∈ T^{(j)}` of the cell `Δ_j(y)`. -/
theorem fieldAverage_gauge (j : ℕ) (hj : j ≤ S.k) (V : GField G S.size)
    (u : Site S.size → G.carrier) :
    fieldAverage S hr j hj (V.gauge u) =
      (fieldAverage S hr j hj V).gauge fun y ↦ u ((S.cells j hj).centre y) := by
  unfold fieldAverage
  rw [GField.cast_gauge, averagePow_gauge]
  refine congrArg _ (funext fun y ↦ congrArg u (funext fun μ ↦ ?_))
  change ((coarseIncl S.L j y μ).val : ZMod S.size) = ((S.L ^ j * (y μ).val : ℕ) : ZMod S.size)
  rw [coarseIncl_apply, ZMod.val_natCast, ← S.fineSize_cellNum (by omega), ZMod.natCast_mod]

/-- The domain `𝒪_W` of the averages read on `W` up to the order `j` is gauge invariant. -/
theorem gauge_mem_fineAvgDomainOn_iff (W : Finset (Site S.size)) {j : ℕ} (hj : j ≤ S.k)
    (V : GField G S.size) (u : Site S.size → G.carrier) :
    V.gauge u ∈ fineAvgDomainOn S hr W j hj ↔ V ∈ fineAvgDomainOn S hr W j hj := by
  refine forall_congr' fun i ↦ forall_congr' fun hi ↦ forall_congr' fun μ ↦
    forall_congr' fun y ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  rw [fieldAverage_gauge, GField.cast_gauge]
  exact avgLoopsAt_gauge G S.L _ _ μ y

end WilsonLoop

/-! ### The cells of a fine site and its neighbour -/

namespace WilsonLoop

section Cells

variable {n m : ℕ} [NeZero n] [NeZero m]

omit [NeZero m] in
/-- The arc of `v + 1` is the arc of `v` or the next one. -/
theorem blockIdx_add_one {s : ℕ} (h : s * m = n) (hs : Odd s) (v : ZMod n) :
    blockIdx s m (v + 1) = blockIdx s m v ∨ blockIdx s m (v + 1) = blockIdx s m v + 1 := by
  set a := v.val with ha
  set k := (s - 1) / 2 with hk
  have hs0 : 0 < s := hs.pos
  have hks : k < s := by omega
  have hv : v + 1 = ((a + 1 : ℕ) : ZMod n) := by
    rw [Nat.cast_add, ha, ZMod.natCast_zmod_val, Nat.cast_one]
  have hlt : a < n := ZMod.val_lt v
  have key : blockIdx s m (v + 1) =
      (((a + k) / s + if s ∣ a + k + 1 then 1 else 0 : ℕ) : ZMod m) := by
    rw [← Nat.succ_div, blockIdx, hv, ZMod.val_natCast]
    rcases Nat.lt_or_ge (a + 1) n with h1 | h1
    · rw [Nat.mod_eq_of_lt h1, show a + 1 + (s - 1) / 2 = a + k + 1 by omega]
    · have e : a + 1 = n := by omega
      rw [e, Nat.mod_self, zero_add, Nat.div_eq_of_lt hks, show a + k + 1 = s * m + k by omega,
        Nat.mul_add_div hs0, Nat.div_eq_of_lt hks, add_zero, ZMod.natCast_self, Nat.cast_zero]
  rw [key, blockIdx]
  split_ifs
  · exact Or.inr (by push_cast; rfl)
  · exact Or.inl (by rw [add_zero])

variable (g : CubeGrid n)

/-- The cube of the neighbour `x + e_μ` of a site is the cube of the site or the next one in the
direction `μ`. -/
theorem CubeGrid.cubeOf_add_unit (x : Site n) (μ : Fin 4) :
    g.cubeOf (x + unit n μ) = g.cubeOf x ∨ g.cubeOf (x + unit n μ) = g.cubeOf x + unit g.num μ := by
  have hσ : ∀ σ, σ ≠ μ → g.cubeOf (x + unit n μ) σ = g.cubeOf x σ := fun σ hσ ↦ by
    simp [CubeGrid.cubeOf, unit, Pi.single_eq_of_ne hσ]
  have hμ : (x + unit n μ) μ = x μ + 1 := by simp [unit]
  rcases blockIdx_add_one g.side_mul_num g.odd_side (x μ) with h | h
  · refine Or.inl (funext fun σ ↦ ?_)
    by_cases hσμ : σ = μ
    · subst hσμ
      simp only [CubeGrid.cubeOf, hμ, h]
    · exact hσ σ hσμ
  · refine Or.inr (funext fun σ ↦ ?_)
    by_cases hσμ : σ = μ
    · subst hσμ
      simp only [CubeGrid.cubeOf, h, Pi.add_apply, unit, Pi.single_eq_same]
    · rw [hσ σ hσμ]
      simp [unit, Pi.single_eq_of_ne hσμ]

end Cells

/-! ### The straight extension and the data -/

section StraightExt

variable {G : GaugeGroup N} (S : Scales)

/-- **The straight extension is gauge covariant**: `Q^{s*}_j(V^u) = (Q^{s*}_j V)^{ũ}` with
`ũ(x) = u(y)` for `x ∈ B^j(y)` (Core, `def:cube-minimiser`(i)). -/
theorem straightExt_gauge (j : ℕ) (hj : j ≤ S.k) (V : GField G (S.cellNum j))
    (u : Site (S.cellNum j) → G.carrier) :
    straightExt S j hj (V.gauge u) =
      (straightExt S j hj V).gauge fun x ↦ u ((S.cells j hj).cubeOf x) := by
  funext μ x
  by_cases h : (S.cells j hj).cubeOf x = (S.cells j hj).cubeOf (x + unit _ μ)
  · simp [GField.gauge, straightExt_of_eq S _ h, ← h]
  · have h' : (S.cells j hj).cubeOf (x + unit _ μ) = (S.cells j hj).cubeOf x + unit _ μ :=
      ((S.cells j hj).cubeOf_add_unit x μ).resolve_left (Ne.symm h)
    calc straightExt S j hj (V.gauge u) μ x
        = u ((S.cells j hj).cubeOf x) * V μ ((S.cells j hj).cubeOf x) *
            (u ((S.cells j hj).cubeOf x + unit (S.cells j hj).num μ))⁻¹ :=
          straightExt_of_ne S _ h
      _ = u ((S.cells j hj).cubeOf x) * straightExt S j hj V μ x *
            (u ((S.cells j hj).cubeOf (x + unit _ μ)))⁻¹ := by
          rw [straightExt_of_ne S _ h, h']

end StraightExt

/-- The centre of the cell of `T^{(i)}` of the image `L y` of a site of `T^{(i+1)}` is the centre
of the cell of `y`. -/
theorem centre_scaleSite {S : Scales} (i : ℕ) (hi : i + 1 ≤ S.k) (y : Site (S.cellNum (i + 1))) :
    (S.cells i (by omega)).centre (fun μ ↦ ((scaleSite S.L y μ).val : ZMod (S.cellNum i))) =
      (S.cells (i + 1) hi).centre y := by
  funext μ
  have h' : S.L * S.cellNum (i + 1) = S.cellNum i := S.L_mul_cellNum_succ (by omega)
  have h1 : S.L * (y μ).val < S.L * S.cellNum (i + 1) :=
    Nat.mul_lt_mul_of_pos_left (y μ).val_lt S.L_pos
  change ((S.L ^ i * (((S.L * (y μ).val : ℕ) : ZMod (S.L * S.cellNum (i + 1))).val :
      ZMod (S.cellNum i)).val : ℕ) : ZMod S.size) = ((S.L ^ (i + 1) * (y μ).val : ℕ) : ZMod S.size)
  rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt h1,
    Nat.mod_eq_of_lt (lt_of_lt_of_eq h1 h'), pow_succ, mul_assoc]

namespace Data

variable {G : GaugeGroup N} {S : Scales}

/-- The gauge transform of data by a gauge transformation `u` of the fine lattice: on `T^{(i)}`,
`i ≤ k`, the transform by the values of `u` at the centres of the cells (`lem:average`(iii)). -/
def gauge (V : Data G S) (u : Site S.size → G.carrier) : Data G S :=
  fun i ↦ if hi : i ≤ S.k then (V i).gauge fun y ↦ u ((S.cells i hi).centre y) else V i

theorem gauge_apply_of_le (V : Data G S) (u : Site S.size → G.carrier) {i : ℕ} (hi : i ≤ S.k) :
    V.gauge u i = (V i).gauge fun y ↦ u ((S.cells i hi).centre y) := by
  simp [gauge, hi]

/-- The background of the gauge transform of data is the gauge transform of the background. -/
theorem background_gauge (V : Data G S) (u : Site S.size → G.carrier) :
    (V.gauge u).background = V.background.gauge u := by
  unfold background
  rw [gauge_apply_of_le _ _ (Nat.zero_le _), GField.cast_gauge]
  refine congrArg _ (funext fun x ↦ congrArg u (funext fun μ ↦ ?_))
  have h : (x μ).val < S.cellNum 0 := by rw [S.cellNum_zero]; exact (x μ).val_lt
  change ((S.L ^ 0 * (((x μ).val : ZMod (S.cellNum 0))).val : ℕ) : ZMod S.size) = x μ
  rw [pow_zero, one_mul, ZMod.val_natCast, Nat.mod_eq_of_lt h, ZMod.natCast_zmod_val]

end Data

/-- Two gauge fields agree at a bond after a gauge transformation if and only if they agree
before. -/
theorem GField.gauge_apply_eq_iff {G : GaugeGroup N} {n : ℕ} (X Y : GField G n)
    (w : Site n → G.carrier) (μ : Fin 4) (y : Site n) :
    X.gauge w μ y = Y.gauge w μ y ↔ X μ y = Y μ y := by
  simp [GField.gauge]

section Problem

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ} {he : e ≤ S.mT}
  {R : ℕ} (hr : G.IsLogRadius r) (D : DomainSeq S e he R) (W : Finset (Site S.size))

/-- The data on the plaquettes of the layers of the gauge transform of data are the gauge
transforms of those of the data (`def:regular-data`, `lem:average`(iii)). -/
theorem dataPlaqField_gauge (V : Data G S) (u : Site S.size → G.carrier) :
    ∀ i (hi : i ≤ S.k), dataPlaqField hr D (V.gauge u) i hi =
      (dataPlaqField hr D V i hi).gauge fun y ↦ u ((S.cells i hi).centre y)
  | 0, hi => Data.gauge_apply_of_le V u hi
  | i + 1, hi => by
    funext μ y
    simp only [dataPlaqField, GField.gauge]
    split_ifs
    · rw [Data.gauge_apply_of_le V u hi]
      rfl
    · rw [Data.gauge_apply_of_le V u (by omega), GField.cast_gauge, blockAverage_gauge]
      simp only [GField.gauge, Function.comp_apply]
      rw [centre_scaleSite i hi, centre_scaleSite i hi]

/-- The regularity of data is gauge invariant. -/
theorem isRegularData_gauge_iff (V : Data G S) (u : Site S.size → G.carrier) (ε₁ : ℝ) :
    IsRegularData hr D W (V.gauge u) ε₁ ↔ IsRegularData hr D W V ε₁ := by
  unfold IsRegularData
  refine forall_congr' fun j ↦ forall_congr' fun hj ↦ forall_congr' fun p ↦
    forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  rw [dataPlaqField_gauge, plaqDev_gauge]

/-- `U ↦ U^u` maps `𝔙_W(V)` onto `𝔙_W(V^u)` (`lem:problem-covariance`). -/
theorem gauge_mem_fieldsWithData_iff (V : Data G S) (U : SupportField G W)
    (u : Site S.size → G.carrier) :
    U.gauge u ∈ fieldsWithData hr D W (V.gauge u) ↔ U ∈ fieldsWithData hr D W V := by
  simp only [fieldsWithData, Set.mem_ofPred_eq]
  refine forall_congr' fun j ↦ forall_congr' fun hj ↦ forall_congr' fun b ↦
    forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  rw [Data.background_gauge, SupportField.extend_gauge, fieldAverage_gauge,
    Data.gauge_apply_of_le _ _ hj, GField.gauge_apply_eq_iff]

/-- The domain of the averages read by the constraints of the layers is gauge invariant. -/
theorem gauge_mem_layerAvgDomain_iff (V : GField G S.size) (u : Site S.size → G.carrier) :
    V.gauge u ∈ layerAvgDomain hr D W ↔ V ∈ layerAvgDomain hr D W := by
  refine forall_congr' fun i ↦ forall_congr' fun hi ↦ forall_congr' fun b ↦
    forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  exact gauge_mem_fineAvgDomainOn_iff S hr _ hi V u

/-- `U ↦ U^u` maps the fields whose continuation lies in `𝒪_W` to those for the transformed data. -/
theorem gauge_mem_avgDomainOn_iff (V : Data G S) (U : SupportField G W)
    (u : Site S.size → G.carrier) :
    U.gauge u ∈ avgDomainOn hr D W (V.gauge u) ↔ U ∈ avgDomainOn hr D W V := by
  simp only [avgDomainOn, Set.mem_ofPred_eq]
  rw [Data.background_gauge, SupportField.extend_gauge, gauge_mem_layerAvgDomain_iff]

/-- The gauge transformation of the fields on a support, as a bijection; its inverse is the
transformation by `u⁻¹`. -/
def _root_.CoreLean.WilsonLoop.SupportField.gaugeEquiv (u : Site S.size → G.carrier) :
    SupportField G W ≃ SupportField G W where
  toFun U := U.gauge u
  invFun U := U.gauge u⁻¹
  left_inv U := by
    change (U.gauge u).gauge u⁻¹ = U
    rw [SupportField.gauge_gauge, inv_mul_cancel, SupportField.gauge_one]
  right_inv U := by
    change (U.gauge u⁻¹).gauge u = U
    rw [SupportField.gauge_gauge, mul_inv_cancel, SupportField.gauge_one]

omit [CompactSpace G.carrier] in
/-- The regular fields `𝔘_W(α)` are gauge invariant, in both directions. -/
theorem gauge_mem_regularFields_iff [NeZero N] (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (hG : G.LieInput) (α : ℝ) (U : SupportField G W)
    (u : Site S.size → G.carrier) :
    U.gauge u ∈ regularFields D W hG α ↔ U ∈ regularFields D W hG α := by
  refine ⟨fun h ↦ ?_, fun h ↦ gauge_mem_regularFields hGc hconn h u⟩
  have := gauge_mem_regularFields hGc hconn h u⁻¹
  rwa [SupportField.gauge_gauge, inv_mul_cancel, SupportField.gauge_one] at this

/-- **`lem:problem-covariance`**: `U ↦ U^u` maps `𝔘_W(α) ∩ 𝔙_W(V)` onto `𝔘_W(α) ∩ 𝔙_W(V^u)`. -/
theorem gauge_mem_constraintSet_iff [NeZero N] (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (hG : G.LieInput) (α : ℝ) (V : Data G S)
    (U : SupportField G W) (u : Site S.size → G.carrier) :
    U.gauge u ∈ constraintSet hr D W hG α (V.gauge u) ↔ U ∈ constraintSet hr D W hG α V :=
  and_congr (gauge_mem_regularFields_iff D W hGc hconn hG α U u)
    (gauge_mem_fieldsWithData_iff hr D W V U u)

/-- **`lem:problem-covariance`**: `U` is minimal for the data `V` if and only if `U^u` is minimal
for the data `V^u`. -/
theorem isMinimal_gauge_iff [NeZero N] (hGc : IsClosed G.mats)
    (hconn : IsConnected (G.carrier : Set GLN)) (hG : G.LieInput) (ε₀ : ℝ) (V : Data G S)
    (U : SupportField G W) (u : Site S.size → G.carrier) :
    IsMinimal hr D W hG ε₀ (V.gauge u) (U.gauge u) ↔ IsMinimal hr D W hG ε₀ V U := by
  have hC := gauge_mem_constraintSet_iff hr D W hGc hconn hG ε₀ V
  unfold IsMinimal
  rw [hC, isMinOn_iff, isMinOn_iff, SupportField.action_gauge]
  refine and_congr_right fun _ ↦ ⟨fun h U' hU' ↦ ?_, fun h U' hU' ↦ ?_⟩
  · rw [← SupportField.action_gauge U' u]
    exact h _ ((hC U' u).2 hU')
  · have e : U' = (U'.gauge u⁻¹).gauge u :=
      ((SupportField.gaugeEquiv W u).right_inv U').symm
    rw [e] at hU'
    rw [e, SupportField.action_gauge]
    exact h _ ((hC _ u).1 hU')

end Problem

end WilsonLoop

namespace WilsonLoop

/-! ### Invariance of the largest value over the minimisers -/

section Argmin

variable {X Y γ β : Type*} [CompleteLattice γ] [CompleteLattice β] {Γ : Set (X × Y)} {A : Y → γ}
  {φ : Y → β} {x x' : X}

/-- A bijection of the fibres over `x` and `x'` which preserves `A` and `φ` preserves the largest
value of `φ` over the minimisers of `A`. -/
theorem argminSupOrTop_eq_of_equiv (e : Y ≃ Y) (hΓ : ∀ y, (x', e y) ∈ Γ ↔ (x, y) ∈ Γ)
    (hA : ∀ y, A (e y) = A y) (hφ : ∀ y, φ (e y) = φ y) :
    argminSupOrTop Γ A φ x' = argminSupOrTop Γ A φ x := by
  have hm : minVal Γ A x' = minVal Γ A x := by
    refine le_antisymm (le_minVal_iff.2 fun y hy ↦ ?_) (le_minVal_iff.2 fun y' hy' ↦ ?_)
    · exact (minVal_le ((hΓ y).2 hy)).trans_eq (hA y)
    · obtain ⟨y, rfl⟩ := e.surjective y'
      exact (minVal_le ((hΓ y).1 hy')).trans_eq (hA y).symm
  have hmem : ∀ y, e y ∈ argmin Γ A x' ↔ y ∈ argmin Γ A x := fun y ↦ by
    simp only [argmin, Set.mem_ofPred_eq, hΓ, hA, hm]
  have hs : argminSup Γ A φ x' = argminSup Γ A φ x := by
    refine le_antisymm (iSup₂_le fun y' hy' ↦ ?_) (iSup₂_le fun y hy ↦ ?_)
    · obtain ⟨y, rfl⟩ := e.surjective y'
      exact (hφ y).trans_le (le_biSup φ ((hmem y).1 hy'))
    · exact (hφ y).symm.trans_le (le_biSup φ ((hmem y).2 hy))
  have hne : (Prod.mk x' ⁻¹' Γ).Nonempty ↔ (Prod.mk x ⁻¹' Γ).Nonempty :=
    ⟨fun ⟨y', hy'⟩ ↦ by
      obtain ⟨y, rfl⟩ := e.surjective y'
      exact ⟨y, (hΓ y).1 hy'⟩, fun ⟨y, hy⟩ ↦ ⟨e y, (hΓ y).2 hy⟩⟩
  by_cases h : (Prod.mk x ⁻¹' Γ).Nonempty
  · rw [argminSupOrTop_of_nonempty h, argminSupOrTop_of_nonempty (hne.2 h), hs]
  · rw [argminSupOrTop_of_not_nonempty h, argminSupOrTop_of_not_nonempty (mt hne.1 h)]

end Argmin

/-! ### The gauge invariance of the plaquette test -/

section CubeTest

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} (C : CubeSystem)
  (hr : G.IsLogRadius r) (eMc M₁ : ℕ) (heMc : eMc ≤ C.mT) (j : ℕ) (hj : j ≤ C.k)
  (c : (C.s j hj).Idx) (hG : G.LieInput) (a₀v a₁v : ℝ)

/-- The gauge transformation of the fine lattice induced by a gauge transformation `u` of
`T^{(j)}`: `ũ(x) = u(y)` for `x ∈ B^j(y)`. -/
def cellGauge (u : Site (C.cellNum j) → G.carrier) : Site C.size → G.carrier :=
  fun x ↦ u ((C.cells j hj).cubeOf x)

/-- **The data of a cube are gauge covariant**: `V_□(V_j^u) = V_□(V_j)^{ũ}`, the gauge
transformation acting on `T^{(i)}` by its values at the centres of the cells
(`lem:average`(iii) and the covariance of the straight extension). -/
theorem cubeData_gauge (V : GField G (C.cellNum j)) (u : Site (C.cellNum j) → G.carrier) :
    cubeData C hr j hj (V.gauge u) = (cubeData C hr j hj V).gauge (cellGauge C j hj u) := by
  funext i
  by_cases hi : i ≤ C.k
  · rw [Data.gauge_apply_of_le _ _ hi]
    simp only [cubeData, hi, ↓reduceDIte]
    rw [straightExt_gauge, fieldAverage_gauge]
    rfl
  · simp [cubeData, Data.gauge, hi]
/-- The regularity of the data of a cube is gauge invariant. -/
theorem isRegularCubeData_gauge_iff (V : GField G (C.cellNum j))
    (u : Site (C.cellNum j) → G.carrier) :
    IsRegularCubeData C hr eMc M₁ heMc j hj c a₁v (V.gauge u) ↔
      IsRegularCubeData C hr eMc M₁ heMc j hj c a₁v V := by
  unfold IsRegularCubeData
  rw [cubeData_gauge, isRegularData_gauge_iff]

/-- **`lem:problem-covariance` for the problem of a cube**: `(V_j, U) ↦ (V_j^u, U^{ũ})` maps the
graph of the problem onto itself. -/
theorem mk_gauge_mem_cubeGraph_iff [NeZero N] (hconn : IsConnected (G.carrier : Set GLN))
    (α : ℝ) (V : GField G (C.cellNum j)) (u : Site (C.cellNum j) → G.carrier)
    (U : SupportField G (cubeSupport C j hj c 4)) :
    (V.gauge u, U.gauge (cellGauge C j hj u)) ∈ cubeGraph C hr eMc M₁ heMc j hj c hG α ↔
      (V, U) ∈ cubeGraph C hr eMc M₁ heMc j hj c hG α := by
  simp only [cubeGraph, cubeConstraintSet, Set.mem_ofPred_eq, Set.mem_inter_iff]
  rw [cubeData_gauge,
    gauge_mem_constraintSet_iff hr _ _ G.isClosed_mats hconn hG, gauge_mem_avgDomainOn_iff hr]

/-- **The plaquette test is gauge invariant**: `f_□(V_j^u) = f_□(V_j)` for every gauge
transformation `u` of `T^{(j)}` (Core, `def:cube-minimiser`(ii) with `lem:problem-covariance`;
the Core uses this when it calls `f_□` a function of the gauge orbit of `V_j`). -/
theorem cubeTest_gauge [NeZero N] (hconn : IsConnected (G.carrier : Set GLN))
    (V : GField G (C.cellNum j)) (u : Site (C.cellNum j) → G.carrier) :
    cubeTest C hr eMc M₁ heMc j hj c hG a₀v a₁v (V.gauge u) =
      cubeTest C hr eMc M₁ heMc j hj c hG a₀v a₁v V := by
  have hiff := isRegularCubeData_gauge_iff C hr eMc M₁ heMc j hj c a₁v V u
  by_cases h : IsRegularCubeData C hr eMc M₁ heMc j hj c a₁v V
  · rw [cubeTest_of_isRegularCubeData h, cubeTest_of_isRegularCubeData (hiff.2 h)]
    exact argminSupOrTop_eq_of_equiv (SupportField.gaugeEquiv _ (cellGauge C j hj u))
      (mk_gauge_mem_cubeGraph_iff C hr eMc M₁ heMc j hj c hG hconn a₀v V u)
      (fun U ↦ by simp only [SupportField.gaugeEquiv, Equiv.coe_fn_mk, SupportField.action_gauge])
      (fun U ↦ cubeTestValue_gauge C j hj c U _)
  · rw [cubeTest_of_not_isRegularCubeData h, cubeTest_of_not_isRegularCubeData (mt hiff.1 h)]

end CubeTest

end WilsonLoop

end CoreLean
