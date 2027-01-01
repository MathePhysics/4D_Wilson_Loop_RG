module

public import CoreLean.WilsonLoop.Core.CellGauge
public import CoreLean.WilsonLoop.Core.EnlargeSitesDistance
public import CoreLean.WilsonLoop.Core.FlowStepData
public import CoreLean.WilsonLoop.ForMathlib.Analysis.Analytic.Units

/-!
# Gauge transformations along the paths of the blocks

Every site of the block of a site `x` is joined to the point of the block by bonds of the block.  A
property of the sites which passes from one end of a bond to the other therefore holds at `x` if it holds at
the point of the block.  For a gauge transformation `g` with `W = M^g` on the bonds of a support
and `g = 1` at the points of the blocks this determines `g` by `W` and `M`: it is holomorphic where `W` and `M` are,
and has values in `G` if they have (Core, `lem:collar-flow`, the start of the flow).

## Main statements

* `CoreLean.WilsonLoop.DomainSeq.HasCollar.induction_bc`.
* `CoreLean.WilsonLoop.DomainSeq.HasCollar.analyticAt_gauge`.
* `CoreLean.WilsonLoop.DomainSeq.HasCollar.gauge_mem`.

## References

* Core `lem:collar-flow`, `def:transport`.
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator Topology

noncomputable section

namespace CoreLean.WilsonLoop

open Finset Blocks Transports SmallFieldBlocks SFBox

/-- **A site is joined to `o` by bonds whose ends are not farther from `o` than the site**, in the distance
`dinf`. -/
theorem bondPathIn_dinf {n : ℕ} [NeZero n] (o x : Site n) :
    BondPathIn (fun y ↦ dinf y o ≤ dinf x o) (d1 o x) o x := by
  obtain ⟨p, hp⟩ := castS_surjective o
  obtain ⟨q, hq₀⟩ : ∃ q : Fin 4 → ℤ, q = p + crdAt o x := ⟨_, rfl⟩
  have hq : castS q = x := by
    rw [hq₀]
    funext i
    change ((p i + crdAt o x i : ℤ) : ZMod n) = _
    rw [Int.cast_add, show (p i : ZMod n) = o i from congrFun hp i]
    simp [crdAt]
  have hd : ∑ i, (p i - q i).natAbs = d1 o x := by
    refine sum_congr rfl fun i _ ↦ ?_
    rw [cd_sub_comm]
    simp [hq₀, crdAt, cd]
  rw [← hd, ← hp, ← hq]
  refine bondPathIn_box fun u hu ↦ ?_
  rw [hp, hq]
  refine dinf_le_iff.2 fun i ↦ le_trans ?_ (dinf_le_iff.1 (le_refl (dinf x o)) i)
  have hi : (u i - p i).natAbs ≤ (crdAt o x i).natAbs := by
    have h := hu i
    simp only [Set.mem_uIcc, hq₀, Pi.add_apply] at h
    omega
  rw [show castS u i - o i = ((u i - p i : ℤ) : ZMod n) by
    rw [Int.cast_sub, show (p i : ZMod n) = o i from congrFun hp i]; rfl]
  exact (cd_intCast_le _).trans hi

namespace DomainSeq

variable {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} {D : DomainSeq S e he R}
  {W : Finset (Site S.size)}

/-- **The point of the block of a site is joined to the site by bonds of a support.** -/
theorem HasCollar.exists_bondPathIn_bc (hW : D.HasCollar W) {x : Site S.size} (hx : x ∈ W) :
    ∃ m, BondPathIn (fun y ↦ y ∈ W) m (bc D.toDomSeq x) x := by
  refine ⟨_, (bondPathIn_dinf (bc D.toDomSeq x) x).mono (fun y hy ↦ ?_) le_rfl⟩
  have hk := D.toDomSeq.sc_le x
  rcases Nat.eq_zero_or_pos (D.toDomSeq.sc x) with h0 | h1
  · have h : bc D.toDomSeq x = x := by
      refine bc_eq_self_of_inLat (S := D.toDomSeq) (y := x) ?_
      rw [h0]
      intro i
      obtain ⟨r, hr⟩ := ZMod.intCast_surjective (x i)
      exact ⟨r, by rw [pow_zero, Nat.cast_one, one_mul, hr]⟩
    rw [h, dinf_self, Nat.le_zero] at hy
    have hyx : y = x := funext fun i ↦ by
      have h₁ : cd (y i - x i) ≤ 0 := dinf_le_iff.1 hy.le i
      exact sub_eq_zero.1 (cd_eq_zero (Nat.le_zero.1 h₁))
    rwa [hyx]
  · have hc := D.bc_toDomSeq_eq_centre_cubeOf x
    have h₁ : dinf y ((S.cells (D.toDomSeq.sc x) hk).centre
        ((S.cells (D.toDomSeq.sc x) hk).cubeOf x)) ≤
          ((S.cells (D.toDomSeq.sc x) hk).side - 1) / 2 + (S.cells (D.toDomSeq.sc x) hk).side * 0 := by
      rw [mul_zero, add_zero, ← hc]
      refine hy.trans ?_
      rw [hc]
      exact (S.cells (D.toDomSeq.sc x) hk).dinf_centre_cubeOf_le x
    have h₃ : (S.cells (D.toDomSeq.sc x) hk).cubeOf y = (S.cells (D.toDomSeq.sc x) hk).cubeOf x :=
      Cubes.near_zero.1 (CubeGrid.near_cubeOf_iff_dinf_centre_le.2 h₁)
    have hxΩ : x ∈ D.Ω (D.toDomSeq.sc x) :=
      D.mem_toDomSeq_Ω.1 ((D.toDomSeq.mem_iff x _).2 le_rfl)
    exact hW.Ω_one_subset (D.Ω_anti h1 (D.isUnion_cells hk x hxΩ (CubeGrid.mem_sites.2 h₃)))

/-- **Induction along the paths of the blocks**: a property which passes along the bonds of a support
holds at a site if it holds at the point of its block. -/
theorem HasCollar.induction_bc (hW : D.HasCollar W) {p : Site S.size → Prop}
    (hstep : ∀ μ y, (μ, y) ∈ bondsIn W → (p y ↔ p (y + unit S.size μ))) {x : Site S.size}
    (hx : x ∈ W) (hbc : p (bc D.toDomSeq x)) : p x := by
  obtain ⟨m, h⟩ := hW.exists_bondPathIn_bc hx
  obtain ⟨γ, h₁, h₂, -, h₃⟩ := h.exists_forall_mem
  rw [← h₂]
  clear h₂ h
  generalize bc D.toDomSeq x = z at h₁ hbc
  induction γ generalizing z with
  | nil => exact hbc
  | cons b γ ih =>
    obtain ⟨rfl, h₁⟩ := h₁
    obtain ⟨h₄, h₅⟩ := List.forall_mem_cons.1 h₃
    refine ih h₅ b.plus h₁ ?_
    obtain ⟨z, μ, s⟩ := b
    cases s
    · have h₆ : z - unit S.size μ + unit S.size μ = z := sub_add_cancel z (unit S.size μ)
      have h₇ := hstep μ (z - unit S.size μ) (mem_bondsIn.2 ⟨h₄.2, by rw [h₆]; exact h₄.1⟩)
      rw [h₆] at h₇
      exact h₇.2 hbc
    · exact (hstep μ z (mem_bondsIn.2 h₄)).1 hbc

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ

/-- **The transformation of a base is holomorphic in the two configurations** which it relates. -/
theorem HasCollar.analyticAt_gauge (hW : D.HasCollar W) {𝓔 : Type*} [NormedAddCommGroup 𝓔]
    [NormedSpace ℂ 𝓔] {q₀ : 𝓔} {V M : 𝓔 → Config N S.size} {g : 𝓔 → Site S.size → (Mat)ˣ}
    (hV : ∀ b ∈ bondsIn W, AnalyticAt ℂ (fun q ↦ (V q b.1 b.2 : Mat)) q₀)
    (hM : ∀ b ∈ bondsIn W, AnalyticAt ℂ (fun q ↦ (M q b.1 b.2 : Mat)) q₀)
    (hVM : ∀ᶠ q in 𝓝 q₀, EqOnBondsIn W (V q) ((M q).gauge (g q)))
    (hg : ∀ x ∈ W, ∀ᶠ q in 𝓝 q₀, g q (bc D.toDomSeq x) = 1) {x : Site S.size} (hx : x ∈ W) :
    AnalyticAt ℂ (fun q ↦ (g q x : Mat)) q₀ := by
  refine hW.induction_bc (p := fun y ↦ AnalyticAt ℂ (fun q ↦ (g q y : Mat)) q₀)
    (fun μ y hb ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩) hx ?_
  · refine (((hV (μ, y) hb).val_units_inv.fun_mul h).fun_mul (hM (μ, y) hb)).congr ?_
    filter_upwards [hVM] with q hq
    have h₁ : V q μ y = g q y * M q μ y * (g q (y + unit S.size μ))⁻¹ := hq (μ, y) hb
    rw [← Units.val_mul, ← Units.val_mul]
    refine congrArg Units.val ?_
    change (V q μ y)⁻¹ * g q y * M q μ y = g q (y + unit S.size μ)
    rw [h₁]; group
  · refine (((hV (μ, y) hb).fun_mul h).fun_mul (hM (μ, y) hb).val_units_inv).congr ?_
    filter_upwards [hVM] with q hq
    have h₁ : V q μ y = g q y * M q μ y * (g q (y + unit S.size μ))⁻¹ := hq (μ, y) hb
    rw [← Units.val_mul, ← Units.val_mul]
    refine congrArg Units.val ?_
    change V q μ y * g q (y + unit S.size μ) * (M q μ y)⁻¹ = g q y
    rw [h₁]; group
  · refine (analyticAt_const (v := (1 : Mat))).congr ?_
    filter_upwards [hg x hx] with q hq
    rw [hq, Units.val_one]

/-- **The transformation of a base has values in a group** if the two configurations have. -/
theorem HasCollar.gauge_mem (hW : D.HasCollar W) {H : Subgroup (Mat)ˣ} {V M : Config N S.size}
    {g : Site S.size → (Mat)ˣ} (hV : ∀ b ∈ bondsIn W, V b.1 b.2 ∈ H)
    (hM : ∀ b ∈ bondsIn W, M b.1 b.2 ∈ H) (hVM : EqOnBondsIn W V (M.gauge g))
    (hg : ∀ x ∈ W, g (bc D.toDomSeq x) = 1) {x : Site S.size} (hx : x ∈ W) : g x ∈ H := by
  refine hW.induction_bc (p := fun y ↦ g y ∈ H) (fun μ y hb ↦ ?_) hx (by rw [hg x hx]; exact H.one_mem)
  have h₁ : V μ y = g y * M μ y * (g (y + unit S.size μ))⁻¹ := hVM (μ, y) hb
  have h₂ : g (y + unit S.size μ) = (V μ y)⁻¹ * g y * M μ y := by rw [h₁]; group
  have h₃ : g y = V μ y * g (y + unit S.size μ) * (M μ y)⁻¹ := by rw [h₁]; group
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h₂]; exact H.mul_mem (H.mul_mem (H.inv_mem (hV (μ, y) hb)) h) (hM (μ, y) hb)
  · rw [h₃]; exact H.mul_mem (H.mul_mem (hV (μ, y) hb) h) (H.inv_mem (hM (μ, y) hb))

end DomainSeq

end CoreLean.WilsonLoop
