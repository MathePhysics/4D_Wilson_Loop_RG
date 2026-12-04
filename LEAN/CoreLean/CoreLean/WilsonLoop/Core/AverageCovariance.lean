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

end WilsonLoop


end CoreLean
