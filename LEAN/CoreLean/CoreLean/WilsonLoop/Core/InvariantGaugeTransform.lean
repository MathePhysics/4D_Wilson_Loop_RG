module

public import CoreLean.LatticeKappa
public import CoreLean.RelativeAverageCov
public import CoreLean.WilsonLoop.Core.MeanBaseChange
public import CoreLean.WilsonLoop.GaugeGroup.Adjoint
public import CoreLean.WilsonLoop.GaugeGroup.GroupMean
public import CoreLean.WilsonLoop.Lattice.ConfigTopology

/-!
# Invariant gauge transformations between invariant configurations — the mean over a group

Two configurations `U₁`, `U₂` of the torus which are both invariant under a finite group `S` of
translations, and which are related by a gauge transformation `U₁^u = U₂` with values in `G`, are
also related by a gauge transformation which is itself invariant under `S`, as soon as `u` moves
by less than a fixed radius under the translations of `S`.  The invariant transformation is the
mean (Core `def:group-mean`(i)) of the translates of `u`:
`v(x) = m({u(x + s)}_{s ∈ S})`.  It takes its values in `G` (`lem:group-mean`), it is invariant
because the mean does not depend on the order of the elements (`lem:group-mean`), and
`U₁^v = U₂` because the mean is covariant, `m({A 𝐖_i B}) = A m({𝐖_i}) B`
(`RelativeAverage.mean_conj`), while the translates `u(· + s)` of `u` all carry `U₁` to `U₂`: at a
bond `(x, x + e_μ)`, `u(x + e_μ + s) = U₂(x, x + e_μ)⁻¹ u(x + s) U₁(x, x + e_μ)` for every `s`.

This is the centre of mass of the orbit of `u` under the action of `S` on the gauge
transformations carrying `U₁` to `U₂`, in the form in which the Core provides it: the
cocycle `s ↦ u⁻¹ u(· + s)` with values in the stabiliser of `U₁` is trivialised by the mean,
including at the configurations whose stabiliser is larger than the centre of `G`.

A gauge transformation between two configurations near `1` moves little along every path
(`Config.norm_gauge_add_sub_le`), which gives the smallness in the applications.

## Main statements

* `CoreLean.Config.norm_gauge_add_unit_sub_le`: `‖u(x + e_μ) - u(x)‖ ≤ ‖U₁(x, x + e_μ) - 1‖ +
  ‖U₂(x, x + e_μ) - 1‖` for `U₁^u = U₂` with `u` unitary.
* `CoreLean.Config.norm_gauge_add_sub_le`: `‖u(x + s) - u(x)‖ ≤ 8nε` if `U₁` and `U₂` lie within
  `ε` of `1` on the torus of side `n`.
* `CoreLean.Config.exists_invariant_gauge_eq_of_norm_add_sub_le`: **the invariant gauge
  transformation** between two configurations invariant under a group `S` of translations, from
  one which moves by at most `ϱ_m/2` under `S`.
* `CoreLean.Config.eventually_exists_invariant_gauge_eq`: **near `1`, invariant configurations
  related by a gauge transformation with values in `G` are related by an invariant one.**
* `CoreLean.StraightExtension.translate_eq_self_iff`: the invariance under a translation, read at
  the sites.

## References

* Core, `def:group-mean`(i), `lem:group-mean` (the mean lies in `G`, does not depend on the order,
  and is covariant), `lem:problem-covariance`.
* Supplement, `S-prop:current-total` ("The lift").
-/

@[expose] public section

open Matrix
open scoped Topology Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

variable {N n : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **A configuration is invariant under the translation by `t` iff its values at `x + t` and
`x` agree.** -/
theorem StraightExtension.translate_eq_self_iff {U : Config N n} {t : Site n} :
    StraightExtension.translate U t = U ↔ ∀ μ x, U μ (x + t) = U μ x := by
  refine ⟨fun h μ x ↦ ?_, fun h ↦ funext fun μ ↦ funext fun x ↦ ?_⟩
  · simpa [StraightExtension.translate] using (congrFun (congrFun h μ) (x + t)).symm
  · simpa [StraightExtension.translate] using (h μ (x - t)).symm

namespace Config

/-! ### A gauge transformation between configurations near `1` moves little -/

/-- **A gauge transformation moves along a bond by at most the distances of the two values from
`1`**: if `U₁^u = U₂` and `u` is unitary at the two ends of the bond `(x, x + e_μ)`, then
`‖u(x + e_μ) - u(x)‖ ≤ ‖U₁(x, x + e_μ) - 1‖ + ‖U₂(x, x + e_μ) - 1‖`, from
`u(x) - u(x + e_μ) = u(x)(1 - U₁) + (U₂ - 1)u(x + e_μ)`. -/
theorem norm_gauge_add_unit_sub_le {U₁ U₂ : Config N n} {u : Site n → GLN}
    (h : U₁.gauge u = U₂) (μ : Fin 4) (x : Site n)
    (hx : (u x : Mat) ∈ unitaryGroup (Fin N) ℂ)
    (hx' : (u (x + unit n μ) : Mat) ∈ unitaryGroup (Fin N) ℂ) :
    ‖(u (x + unit n μ) : Mat) - u x‖ ≤ ‖(U₁ μ x : Mat) - 1‖ + ‖(U₂ μ x : Mat) - 1‖ := by
  have hU : U₂ μ x * u (x + unit n μ) = u x * U₁ μ x := by
    rw [← h, gauge, inv_mul_cancel_right]
  have e : (u (x + unit n μ) : Mat) - u x =
      -((u x : Mat) * (1 - U₁ μ x) + ((U₂ μ x : Mat) - 1) * u (x + unit n μ)) := by
    have hU' := congrArg (fun W : GLN ↦ (W : Mat)) hU
    simp only [Units.val_mul] at hU'
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hU']
    abel
  rw [e, norm_neg]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [CStarRing.norm_mem_unitary_mul _ hx, CStarRing.norm_mul_mem_unitary _ hx', norm_sub_rev]

/-- **A gauge transformation between two configurations near `1` is nearly constant**: on the
torus of side `n`, if `U₁^u = U₂` with `u` unitary and `U₁`, `U₂` within `ε` of `1` on every
bond, then `‖u(x + s) - u(x)‖ ≤ 8nε` for all sites `x`, `s`.  The site `x + s` is reached from `x`
along at most `n` bonds in each of the four directions, along each of which `u` moves by at most
`2ε` (`norm_gauge_add_unit_sub_le`). -/
theorem norm_gauge_add_sub_le [NeZero n] {U₁ U₂ : Config N n} {u : Site n → GLN}
    (h : U₁.gauge u = U₂) (hu : ∀ x, (u x : Mat) ∈ unitaryGroup (Fin N) ℂ) {ε : ℝ}
    (h₁ : ∀ μ x, ‖(U₁ μ x : Mat) - 1‖ ≤ ε) (h₂ : ∀ μ x, ‖(U₂ μ x : Mat) - 1‖ ≤ ε)
    (x s : Site n) : ‖(u (x + s) : Mat) - u x‖ ≤ 8 * n * ε := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans (h₁ 0 0)
  -- along `m` bonds in the direction `μ`
  have hline : ∀ μ (m : ℕ) x, ‖(u (x + m • unit n μ) : Mat) - u x‖ ≤ 2 * m * ε := by
    intro μ m
    induction m with
    | zero => intro x; simp
    | succ m ih =>
      intro x
      have hstep := norm_gauge_add_unit_sub_le h μ (x + m • unit n μ) (hu _) (hu _)
      rw [succ_nsmul, ← add_assoc]
      calc ‖(u (x + m • unit n μ + unit n μ) : Mat) - u x‖
          ≤ ‖(u (x + m • unit n μ + unit n μ) : Mat) - u (x + m • unit n μ)‖ +
              ‖(u (x + m • unit n μ) : Mat) - u x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ (ε + ε) + 2 * m * ε := add_le_add (hstep.trans (add_le_add (h₁ _ _) (h₂ _ _))) (ih x)
        _ = 2 * ((m + 1 : ℕ) : ℝ) * ε := by push_cast; ring
  -- along the coordinates of `s` in the directions of a set `T`
  have hsum : ∀ T : Finset (Fin 4), ‖(u (x + ∑ μ ∈ T, (s μ).val • unit n μ) : Mat) - u x‖ ≤
      ∑ μ ∈ T, 2 * ((s μ).val : ℝ) * ε := by
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert μ T hμ ih =>
      rw [Finset.sum_insert hμ, Finset.sum_insert hμ, add_comm ((s μ).val • unit n μ), ← add_assoc]
      exact (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add (hline μ _ _) ih)
  have hs : ∑ μ, (s μ).val • unit n μ = s := by
    ext ν
    rw [Finset.sum_apply, Finset.sum_eq_single ν (fun μ _ hμ ↦ by simp [unit, hμ.symm])
      (by simp)]
    simp [unit, nsmul_eq_mul]
  calc ‖(u (x + s) : Mat) - u x‖ ≤ ∑ μ : Fin 4, 2 * ((s μ).val : ℝ) * ε := by
        simpa only [hs] using hsum Finset.univ
    _ ≤ ∑ _μ : Fin 4, 2 * (n : ℝ) * ε :=
        Finset.sum_le_sum fun μ _ ↦ by gcongr; exact (ZMod.val_lt (s μ)).le
    _ = 8 * n * ε := by simp; ring

/-! ### The invariant gauge transformation -/

/-- **The invariant gauge transformation between two invariant configurations** (Core
`def:group-mean`(i), `lem:group-mean`, `lem:problem-covariance`; Supplement
`S-prop:current-total`, "The lift"): let `S` be a group of translations of the torus, `U₁` a
configuration with values in `G` and `U₂ = U₁^u` for a gauge transformation `u` with values in
`G`, both configurations invariant under the translations of `S`.  If `u` moves by at most
`ϱ_m/2` under these translations, `ϱ_m = min{2^{-10}, r_G/8}` the radius of the mean, then
`U₂ = U₁^v` for a gauge transformation `v` with values in `G` which is invariant under `S`: the
mean `v(x) = m({u(x + s)}_{s ∈ S})` of the translates of `u`.

The mean lies in `G` (`IsLogRadius.mean_mem_of_norm_sub_one_le`), it does not depend on the order
of the elements, so that it is invariant
(`MeanTransports.mean_family_eq_of_norm_expsRel_le`), and it is covariant
(`RelativeAverage.mean_conj`): the families of the two ends of a bond `(x, x + e_μ)` are related
by `u(x + e_μ + s) = U₂(x, x + e_μ)⁻¹ u(x + s) U₁(x, x + e_μ)`, since every translate of `u`
carries `U₁` to `U₂`. -/
theorem exists_invariant_gauge_eq_of_norm_add_sub_le [NeZero n] {G : GaugeGroup N} (hG : G.LieInput)
    {r : ℝ} (hr : G.IsLogRadius r) (S : AddSubgroup (Site n)) {U₁ U₂ : Config N n}
    (hU₁ : LatticeKappa.IsGField G U₁) (h₁ : ∀ s ∈ S, ∀ μ x, U₁ μ (x + s) = U₁ μ x)
    (h₂ : ∀ s ∈ S, ∀ μ x, U₂ μ (x + s) = U₂ μ x) {u : Site n → GLN} (hu : ∀ x, u x ∈ G.carrier)
    (h : U₁.gauge u = U₂)
    (hsmall : ∀ s ∈ S, ∀ x, ‖(u (x + s) : Mat) - u x‖ ≤ GaugeGroup.meanRadiusOf r / 2) :
    ∃ v : Site n → GLN, (∀ x, v x ∈ G.carrier) ∧ (∀ s ∈ S, ∀ x, v (x + s) = v x) ∧
      U₁.gauge v = U₂ := by
  classical
  obtain ⟨k, ⟨e⟩⟩ : ∃ k, Nonempty (Fin k ≃ S) := ⟨_, ⟨(Finite.equivFin S).symm⟩⟩
  -- the family of the translates of `u` at `x`, with its member `u(x)` at `a`
  set W : Site n → Fin k → GLN := fun x i ↦ u (x + (e i : Site n)) with hW
  set a : Fin k := e.symm 0
  have hk : 0 < k := a.pos
  have hWa : ∀ x, W x a = u x := fun x ↦ by simp [W, a]
  have hρ := GaugeGroup.meanRadiusOf_le_inv_1024 r
  have hρ₈ := GaugeGroup.meanRadiusOf_le_div_eight r
  have hρ₀ := (GaugeGroup.meanRadiusOf_pos hr.pos).le
  have hq : ∀ x i, ‖((W x i * (W x a)⁻¹ : GLN) : Mat) - 1‖ ≤ GaugeGroup.meanRadiusOf r / 2 := by
    intro x i
    have e₁ : ((W x i * (W x a)⁻¹ : GLN) : Mat) - 1 =
        ((W x i : Mat) - W x a) * (((W x a)⁻¹ : GLN) : Mat) := by
      rw [Matrix.sub_mul, ← Units.val_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    rw [e₁, CStarRing.norm_mul_mem_unitary _ (G.unitary _ (G.carrier.inv_mem (hW ▸ hu _))), hWa]
    exact hsmall _ (e i).2 x
  have hmem : ∀ x i, W x i * (W x a)⁻¹ ∈ G.carrier := fun x i ↦
    G.carrier.mul_mem (hu _) (G.carrier.inv_mem (hu _))
  have hY : ∀ x i, ‖MeanTransports.expsRel (W x) a i‖ ≤ 1 / 1024 := fun x i ↦ by
    have hπ := Real.pi_lt_four
    have hq' := hq x i
    have h₃ : Real.pi / 2 * ‖((W x i * (W x a)⁻¹ : GLN) : Mat) - 1‖ ≤ 2 * (1 / 2048) :=
      mul_le_mul (by linarith) (by linarith) (norm_nonneg _) (by norm_num)
    exact (hr.norm_smul_logM_le (hmem x i) (hq'.trans (by linarith))).trans
      (h₃.trans (by norm_num))
  -- the mean of the translates
  refine ⟨fun x ↦ MeanTransports.mean (MeanTransports.expsRel (W x) a) (W x a), fun x ↦
    hr.mean_mem_of_norm_sub_one_le hG hk (fun i ↦ hu _) (hu _) fun i ↦ (hq x i).trans
      (by linarith), fun s hs x ↦ ?_, ?_⟩
  · -- the family at `x + s` is the family at `x`, reordered
    refine MeanTransports.mean_family_eq_of_norm_expsRel_le hk (W x) (W (x + s))
      ((e.trans (Equiv.subRight ⟨s, hs⟩)).trans e.symm) (fun i ↦ ?_) a a
      (fun i ↦ (hq x i).trans_lt (by linarith)) (hY x)
    simp only [W, Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.subRight_apply,
      AddSubgroup.coe_sub]
    congr 1
    abel
  · funext μ x
    set A := (U₂ μ x)⁻¹
    set B := U₁ μ x
    have hA : A ∈ G.carrier := G.carrier.inv_mem <| by
      rw [← h]
      exact G.carrier.mul_mem (G.carrier.mul_mem (hu _) (hU₁ μ x)) (G.carrier.inv_mem (hu _))
    -- the family at `x + e_μ` is `A (family at x) B`
    have hfam : ∀ i, W (x + unit n μ) i = A * W x i * B := fun i ↦ by
      have hb := congrFun (congrFun h μ) (x + (e i : Site n))
      rw [gauge, h₁ _ (e i).2, h₂ _ (e i).2] at hb
      simp only [W, A, B, ← hb, add_right_comm x (unit n μ)]
      group
    have hrel : MeanTransports.expsRel (W (x + unit n μ)) a =
        fun i ↦ Ad A (MeanTransports.expsRel (W x) a i) := by
      funext i
      simp only [MeanTransports.expsRel, hfam]
      rw [show A * W x i * B * (A * W x a * B)⁻¹ = A * (W x i * (W x a)⁻¹) * A⁻¹ by group,
        Ad_smul, ← LogM_Ad]
      rfl
    have hv : MeanTransports.mean (MeanTransports.expsRel (W (x + unit n μ)) a)
        (W (x + unit n μ) a) =
          A * MeanTransports.mean (MeanTransports.expsRel (W x) a) (W x a) * B := by
      rw [hrel, hfam a]
      refine RelativeAverage.mean_conj hk A B (fun X ↦ ?_) (hY x) (W x a)
      rw [← RelativeAverage.AdL_apply, RelativeAverage.norm_AdL_apply (G.unitary _ hA)]
      linarith [norm_nonneg X]
    rw [gauge, hv]
    simp only [A, B]
    group

/-- **Near `1`, invariant configurations related by a gauge transformation with values in `G`
are related by an invariant one** (Core `def:group-mean`(i), `lem:group-mean`; Supplement
`S-prop:current-total`, "The lift"): for a group `S` of translations of the torus, for `U₁`, `U₂`
near `1`, `U₁` with values in `G` and both invariant under `S`, if `U₁^u = U₂` for a gauge
transformation `u` with values in `G`, then `U₁^v = U₂` for a gauge transformation `v` with
values in `G` which is invariant under `S`.  Near `1` the transformation `u` moves by at most
`ϱ_m/2` (`norm_gauge_add_sub_le`), and the mean of its translates is invariant
(`exists_invariant_gauge_eq_of_norm_add_sub_le`).

The nearness is needed: at `U₁ = 1`, a transformation with `u(x + s) = u(x) c_s` for a nontrivial
homomorphism `c : S → G` carries `1` to an invariant pure gauge `1^u`, and the transformations
which do so are the `u k`, `k` constant, none of which is invariant. -/
theorem eventually_exists_invariant_gauge_eq [NeZero n] {G : GaugeGroup N} (hG : G.LieInput)
    {r : ℝ} (hr : G.IsLogRadius r) (S : AddSubgroup (Site n)) :
    ∀ᶠ p : Config N n × Config N n in 𝓝 (1, 1), LatticeKappa.IsGField G p.1 →
      (∀ s ∈ S, ∀ μ x, p.1 μ (x + s) = p.1 μ x) → (∀ s ∈ S, ∀ μ x, p.2 μ (x + s) = p.2 μ x) →
      ∀ u : Site n → GLN, (∀ x, u x ∈ G.carrier) → p.1.gauge u = p.2 →
        ∃ v : Site n → GLN, (∀ x, v x ∈ G.carrier) ∧ (∀ s ∈ S, ∀ x, v (x + s) = v x) ∧
          p.1.gauge v = p.2 := by
  -- the bound on the configurations under which the gauge transformation moves by `ϱ_m/2`
  set ε := GaugeGroup.meanRadiusOf r / (16 * n)
  have hε : 0 < ε := div_pos (GaugeGroup.meanRadiusOf_pos hr.pos)
    (mul_pos (by norm_num) (Nat.cast_pos.2 (NeZero.pos _)))
  have hnear (f : Config N n × Config N n → Config N n) (hf : Filter.Tendsto f (𝓝 (1, 1)) (𝓝 1)) :
      ∀ᶠ p in 𝓝 (1, 1), ∀ μ x, ‖((f p μ x : GLN) : Mat) - 1‖ ≤ ε :=
    Filter.eventually_all.2 fun μ ↦ Filter.eventually_all.2 fun x ↦
      (tendsto_nhds_iff.1 hf μ x).eventually (Metric.closedBall_mem_nhds 1 hε) |>.mono
        fun _ h ↦ by simpa [dist_eq_norm] using h
  filter_upwards [hnear Prod.fst (continuous_fst.tendsto' _ _ rfl),
    hnear Prod.snd (continuous_snd.tendsto' _ _ rfl)] with p h₁ h₂ hG₁ hi₁ hi₂ u hu he
  refine exists_invariant_gauge_eq_of_norm_add_sub_le hG hr S hG₁ hi₁ hi₂ hu he fun s _ x ↦
    (norm_gauge_add_sub_le he (fun z ↦ G.unitary _ (hu z)) h₁ h₂ x s).trans (le_of_eq ?_)
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne _)
  simp only [ε]
  field_simp
  ring

end Config

end CoreLean
