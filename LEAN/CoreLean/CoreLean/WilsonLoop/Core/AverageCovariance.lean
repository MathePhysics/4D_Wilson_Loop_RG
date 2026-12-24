module

public import CoreLean.WilsonLoop.Core.FieldAverageDomain

@[expose] public section

/-!
# The gauge covariance of the average

This file proves the covariance of the average of the Core
(`Continuum Limit Drafts/BALABAN_CORE.tex`) under gauge transformations, in the form in which
`CoreLean.WilsonLoop` defines it (the logarithm on the ball of radius `r_G`), for one step, for
the iterated average and for the averages of the fine lattice, and the gauge invariance of the
domains on which the averages take the first branch of `eq:average`.  The consequences for the
variational problem (`lem:problem-covariance`) are `Core/VariationalCovariance.lean`.
## The statement of the Core

* `lem:average`(iii): `M(U^u)(c) = u(c₋) M(U)(c) u(c₊)⁻¹` for a gauge transformation `u`
  of the fine lattice, the coarse sites being identified with the fine sites at the centres of
  their blocks; the loops of `c` are conjugated by `u(c₋)`, so that the domain `𝒪_c` is gauge
  invariant.  Iterated, `M^j(U^u) = M^j(U)^{u ∘ L^j}` with the restriction of `u` to `T^{(j)}`.

## Main definitions

* `CoreLean.WilsonLoop.coarseIncl`: the inclusion `y ↦ L^k y` of a lattice in the lattice `k`
  steps finer.

## Main results

* `CoreLean.Average.avg_covariant_of_conj`: `lem:average`(iii) for any domain and logarithm which
  are invariant, respectively covariant, under the conjugations by a subgroup (the statement
  `CoreLean.Average.avg_covariant` asks also the behaviour under inversion, which the ball of
  radius `r_G` has only for unitary matrices).
* `CoreLean.Average.inBall_conj`, `CoreLean.Average.logU_conj`: the ball and the logarithm of the
  Core are invariant, respectively covariant, under the conjugation by a unitary matrix.
* `CoreLean.AverageHolo.avgG_gauge_of_conj`: the average of a block is gauge covariant, for any
  domain and logarithm which are invariant, respectively covariant, under the conjugations by `S`.
* `CoreLean.Config.blockAverage_gauge`, `CoreLean.WilsonLoop.blockAverage_gauge`: the average is
  gauge covariant; at a bond `c` the first asks only `u(c₋) ∈ G`.
* `CoreLean.WilsonLoop.averagePow_gauge`, `CoreLean.WilsonLoop.fieldAverage_gauge`,
  `CoreLean.WilsonLoop.gauge_mem_avgDomain_iff`, `CoreLean.WilsonLoop.avgLoopsAt_gauge`,
  `CoreLean.WilsonLoop.gauge_mem_fineAvgDomainOn_iff`,
  `CoreLean.WilsonLoop.gauge_mem_layerAvgDomain_iff`: the iterated average is covariant, and its
  domains (the global `𝒪` and the domains `𝒪_W` read on a support) are gauge invariant.

## References

* Core, `def:average`, `lem:average`(iii).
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
      rw [CoreLean.Ad_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [CoreLean.Ad_sum]
      refine Finset.sum_congr rfl fun Γ _ ↦ ?_
      rw [CoreLean.Ad_sum]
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
  rw [Units.val_mul, Units.val_mul, ← CoreLean.LogM_Ad]
  rfl

/-- **The ball `‖W - 1‖ ≤ r` is invariant under the inversion of a unitary matrix**
(`lem:average`(i): "`‖W⁻¹ - 1‖ = ‖W - 1‖`"; upstream's `CoreLean.norm_inv_sub_one`). -/
theorem inBall_inv {W : GLN} (hW : (W : Mat) ∈ unitaryGroup (Fin N) ℂ) (r : ℝ) :
    InBall r W⁻¹ ↔ InBall r W := by
  unfold InBall
  rw [norm_inv_sub_one hW]

/-- **The logarithm of the inverse** (`lem:average`(i), `lem:logarithm`(i)): for `W ∈ G` in the
ball of radius `r_G`, `log W⁻¹ = -log W`.  Both are `i` times the unique element of `𝔤` of norm less
than `π` whose exponential they are (`lem:logarithm`(ii), `GaugeGroup.IsLogRadius.chart`), and
`e^{-iA} = (e^{iA})⁻¹`.  Upstream's `AverageHolo.LogM_inv` proves the same identity from the series
for `‖W - 1‖ ≤ 1/4`, without the group. -/
theorem logU_inv_of_mem {G : GaugeGroup N} {r : ℝ} (hr : G.IsLogRadius r) {W : GLN}
    (hW : W ∈ G.carrier) (hb : InBall r W) : logU W⁻¹ = -logU W := by
  obtain ⟨A, hA, hAn, hexp, hlog, -⟩ := hr.chart W hW hb
  have hW' : W⁻¹ ∈ G.carrier := G.carrier.inv_mem hW
  have hb' : InBall r W⁻¹ := (inBall_inv (G.unitary _ hW) r).2 hb
  obtain ⟨A', -, -, -, hlog', huniq⟩ := hr.chart W⁻¹ hW' hb'
  have hneg : -A = A' := huniq (-A) (G.neg_mem_lie hA) (by rwa [norm_neg]) <| by
    rw [Matrix.coe_units_inv, ← hexp, smul_neg, Matrix.exp_neg]
  unfold logU
  rw [hlog', hlog, ← hneg, smul_neg]

/-- The ball `‖W - 1‖ ≤ r` is invariant under the conjugation by an element of a gauge group. -/
theorem inBall_conj_of_mem {G : GaugeGroup N} {r : ℝ} (g : GLN) (hg : g ∈ G.carrier) (W : GLN) :
    InBall r (g * W * g⁻¹) ↔ InBall r W :=
  inBall_conj (G.unitary g hg) (G.unitary _ (G.carrier.inv_mem hg)) r W

/-- **`lem:average`(iii) for the average of the Core**, with the logarithm on the ball of radius
`r`, for a gauge transformation with values in a gauge group. -/
theorem avg_inBall_covariant {G : GaugeGroup N} (r : ℝ) (g : ∀ x, P x → GLN) (h : ι → GLN)
    (g' : ∀ x, P' x → GLN) (k : GLN) (um up : GLN) (hum : um ∈ G.carrier) (ux ux' : ι → GLN) :
    avg (InBall r) logU (fun x Γ ↦ um * g x Γ * (ux x)⁻¹) (fun x ↦ ux x * h x * (ux' x)⁻¹)
        (fun x Γ' ↦ up * g' x Γ' * (ux' x)⁻¹) (um * k * up⁻¹) =
      um * avg (InBall r) logU g h g' k * up⁻¹ :=
  avg_covariant_of_conj (S := G.carrier) inBall_conj_of_mem (fun g _ W _ ↦ logU_conj g W)
    g h g' k um up hum ux ux'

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

/-- **`lem:average`(iii) for the average `avgG` of a block, for any domain and logarithm** which
are invariant, respectively covariant, under the conjugations by a subgroup `S`: the average of a
gauge transform at the bond from the centre `L y` of a block is `u(c₋) M(U)(c) u(c₊)⁻¹`.  Only the
value `u(c₋)` needs to lie in `S` (`Average.avg_covariant_of_conj`). -/
theorem AverageHolo.avgG_gauge_of_conj {S : Subgroup GLN} {inN : GLN → Prop} {log : GLN → Mat}
    (hN : ∀ g ∈ S, ∀ W, inN (g * W * g⁻¹) ↔ inN W)
    (hlog : ∀ g ∈ S, ∀ W, inN W → log (g * W * g⁻¹) = Ad g (log W)) {n : ℕ} [NeZero n]
    (L : ℕ) [NeZero (L * n)] (U : Config N (L * n)) (u : Site (L * n) → GLN) (μ : Fin 4)
    (y : Site n) (hu : u (WilsonLoop.scaleSite L y) ∈ S) :
    avgG inN log (U.gauge u) (WilsonLoop.scaleSite L y) μ (L / 2) L =
      u (WilsonLoop.scaleSite L y) * avgG inN log U (WilsonLoop.scaleSite L y) μ (L / 2) L *
        (u (WilsonLoop.scaleSite L (y + unit n μ)))⁻¹ := by
  have e1 : ∀ x : Pts (L / 2), ofs (ofs (WilsonLoop.scaleSite L y) (offP (L / 2) x))
      (Pi.single μ (L : ℤ)) =
      ofs (ofs (WilsonLoop.scaleSite L y) (Pi.single μ (L : ℤ))) (offP (L / 2) x) := fun x ↦ by
    rw [ofs_ofs, ofs_ofs, add_comm]
  unfold avgG avgZ
  simp only [hol_gauge_stair_offP, hol_gauge_segZ_natCast, e1]
  rw [← ofs_scaleSite_single]
  exact Average.avg_covariant_of_conj hN hlog _ _ _ _ _ _ hu _ _

/-- **`lem:average`(iii)**: the average of a gauge transform is the gauge transform of the
average, `M(U^u)(c) = u(c₋) M(U)(c) u(c₊)⁻¹`, the coarse sites being the centres `L y` of their
blocks.  Only the value `u(c₋)` needs to lie in `G` (it conjugates the loops of `c`); the values
of `u` elsewhere are arbitrary invertible matrices, so that the statement applies to gauge
transformations given on a part of the lattice only, as in `lem:unit-average-bond`. -/
theorem Config.blockAverage_gauge {G : GaugeGroup N} {n : ℕ} [NeZero n] (r : ℝ) (L : ℕ)
    [NeZero (L * n)] (U : Config N (L * n)) (u : Site (L * n) → GLN) (μ : Fin 4) (y : Site n)
    (hu : u (WilsonLoop.scaleSite L y) ∈ G.carrier) :
    (U.gauge u).blockAverage r L μ y = u (WilsonLoop.scaleSite L y) * U.blockAverage r L μ y *
      (u (WilsonLoop.scaleSite L (y + unit n μ)))⁻¹ :=
  AverageHolo.avgG_gauge_of_conj (S := G.carrier) Average.inBall_conj_of_mem
    (fun g _ W _ ↦ Average.logU_conj g W) L U u μ y hu

/-- The loops of the average of a gauge transform lie in the ball if and only if those of the
field do: `⋂_c 𝒪_c` is gauge invariant (`lem:average`(iii)). -/
theorem Config.avgLoopsIn_gauge {G : GaugeGroup N} {n : ℕ} (r : ℝ) (L : ℕ) [NeZero (L * n)]
    (U : Config N (L * n)) (u : Site (L * n) → GLN) (hu : ∀ z, u z ∈ G.carrier) :
    (U.gauge u).AvgLoopsIn r L ↔ U.AvgLoopsIn r L := by
  unfold Config.AvgLoopsIn
  refine forall_congr' fun μ ↦ forall_congr' fun y ↦ forall_congr' fun x ↦
    forall_congr' fun Γ ↦ forall_congr' fun Γ' ↦ ?_
  rw [hol_lpathZ_gauge]
  exact Average.inBall_conj_of_mem _ (hu _) _

/-- The loops of one bond of the average of a gauge transform lie in the ball if and only if those
of the field do: `𝒪_c` is gauge invariant (`lem:average`(iii)). -/
theorem Config.avgLoopsAt_gauge {G : GaugeGroup N} {n : ℕ} (r : ℝ) (L : ℕ) [NeZero (L * n)]
    (U : Config N (L * n)) (u : Site (L * n) → GLN) (hu : ∀ z, u z ∈ G.carrier) (μ : Fin 4)
    (y : Site n) : (U.gauge u).AvgLoopsAt r L μ y ↔ U.AvgLoopsAt r L μ y := by
  unfold Config.AvgLoopsAt
  refine forall_congr' fun x ↦ forall_congr' fun Γ ↦ forall_congr' fun Γ' ↦ ?_
  rw [hol_lpathZ_gauge]
  exact Average.inBall_conj_of_mem _ (hu _) _

namespace WilsonLoop

variable (G : GaugeGroup N) [CompactSpace G.carrier] {r : ℝ} (hr : G.IsLogRadius r) (L : ℕ)
  {n : ℕ} [NeZero n] [NeZero (L * n)]

/-- **`lem:average`(iii)** for the gauge fields with values in `G`:
`M(V^u) = M(V)^{u ∘ L}`, the gauge transformation of the coarse lattice being the restriction of
`u` to the centres `L y` of the blocks. -/
theorem blockAverage_gauge (V : GField G (L * n)) (u : Site (L * n) → G.carrier) :
    blockAverage G hr L (V.gauge u) = (blockAverage G hr L V).gauge (u ∘ scaleSite L) := by
  funext μ y
  exact Subtype.ext <| Config.blockAverage_gauge r L _ _ μ y (u _).2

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

namespace WilsonLoop

/-! ### The domain read by the constraints of the layers -/

section LayerAvgDomain

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ} {S : Scales} {e : ℕ} {he : e ≤ S.mT}
  {R : ℕ} (hr : G.IsLogRadius r) (D : DomainSeq S e he R) (W : Finset (Site S.size))

/-- The domain of the averages read by the constraints of the layers is gauge invariant. -/
theorem gauge_mem_layerAvgDomain_iff (V : GField G S.size) (u : Site S.size → G.carrier) :
    V.gauge u ∈ layerAvgDomain hr D W ↔ V ∈ layerAvgDomain hr D W := by
  refine forall_congr' fun i ↦ forall_congr' fun hi ↦ forall_congr' fun b ↦
    forall_congr' fun _ ↦ forall_congr' fun _ ↦ forall_congr' fun _ ↦ ?_
  exact gauge_mem_fineAvgDomainOn_iff S hr _ hi V u

end LayerAvgDomain

end WilsonLoop

end CoreLean
