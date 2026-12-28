module

public import CoreLean.WilsonLoop.Core.ComplexData
public import CoreLean.WilsonLoop.Core.BoundaryField
public import CoreLean.CurrentExpansion
public import CoreLean.DA1
public import CoreLean.NearDataGeom

/-!
# The transports `τ_x(𝐔)` of the step at a complex configuration

Core, `def:boundary-field`(iii) and `def:component-weight`(v): at a site `x` of `Ω_{n+1}`, `τ_x(𝐔)` is the mean transport of `M^n(𝐔)` from the centre of the cell of
order `n + 1` of `x` to its cell of order `n`, and it is `1` at the other sites. At `𝐔 = e^{iX}F` with `F` in the axial gauge it is holomorphic in `X` and within a
multiple of `‖X‖` of `1` (`exists_cStepTransport_moved`), as in the proof of `lem:component-weight`(iv), "The configurations of the walks at the pair".
-/

@[expose] public section

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean

namespace WilsonLoop

open MultiscaleAverages Lattices Blocks CubeGrid RelativeAverage AverageHolo DomainSeq

variable {N : ℕ}

local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

/-- **The transport `τ_x(𝐔)`** (see the module documentation). -/
def DomainSeq.cStepTransport {S : Scales} {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) (n : ℕ) (hn : n + 1 ≤ S.k)
    (V : Config N (nn S.blockRadius S.mT S.k 0)) (x : Site S.size) : GLN :=
  if x ∈ D.Ω (n + 1) then S.meanTrans hn (S.cAverage (Nat.le_of_succ_le hn) V) ((S.cells n (Nat.le_of_succ_le hn)).cubeOf x) else 1

variable {G : GaugeGroup N} [CompactSpace G.carrier] {r : ℝ}

/-- **The transport at `e^{iX}F`, for `F` in the axial gauge near `x`** (see the module documentation). -/
theorem exists_cStepTransport_moved [NeZero N] (hG : G.LieInput) (hcx : G.carrier ≤ G.complexified) (hr : G.IsLogRadius r) (L : ℕ) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ {S : Scales}, S.L = L → 2 ≤ S.mT → ∀ {e : ℕ} {he : e ≤ S.mT} {R : ℕ} (D : DomainSeq S e he R) (P : BoundaryNumbers G S e R),
      P.r = r → P.𝔱 = TransportRule.mean S P.hr P.hG → ∀ {n : ℕ} (hn : n + 1 ≤ S.k) {F : GField G S.size} {W : Finset (Site S.size)} {a : ℝ}, 0 ≤ a → a ≤ c →
      (∀ y ν σ, plaqCorners y ν σ ⊆ W → (plaqDev F (y, ν, σ) : ℝ) ≤ a * (S.spacing 0 / S.spacing n) ^ 2) →
    ∀ x : Site S.size, (∀ y, dinf x y ≤ 2 * S.L ^ (n + 1) → y ∈ W) → (x ∈ D.Ω (n + 1) → P.𝔱.chainStep P.hr F n x = 1) →
    ∀ X : Fin 4 → Site (nn S.blockRadius S.mT S.k 0) → Mat, (∀ ρ z, X ρ z ∈ G.lieC) → ∀ t : ℝ, 0 < t → t ≤ c → ‖X‖ < t * ((S.L : ℝ) ^ n)⁻¹ →
      D.cStepTransport n hn (moveC (F.cast S.size_eq_nn).toConfig X) x ∈ G.complexified ∧
      ‖((D.cStepTransport n hn (moveC (F.cast S.size_eq_nn).toConfig X) x : GLN) : Mat) - 1‖ ≤ K * t ∧
      AnalyticAt ℂ (fun X' => ((D.cStepTransport n hn (moveC (F.cast S.size_eq_nn).toConfig X') x : GLN) : Mat)) X := by
  obtain ⟨c, K, hc, hK, H⟩ := exists_meanTrans_moved (N := N) hG hcx hr L
  refine ⟨c, K, hc, hK, ?_⟩
  intro S hSL hmT e he R D P hPr hPt n hn F W a ha hac hP x hW hax X hX t ht htc hXn
  unfold DomainSeq.cStepTransport
  by_cases hx : x ∈ D.Ω (n + 1)
  swap
  · simp only [ite_eq_right hx, Units.val_one, sub_self, norm_zero]
    exact ⟨Subgroup.one_mem _, (mul_pos hK ht).le, analyticAt_const⟩
  simp only [ite_eq_left hx]
  obtain ⟨r', hr', hG', 𝔱, e', he', hle, hR, M', a₀, b₀⟩ := P
  dsimp only at hPr hPt hax
  subst hPr
  change 𝔱 = TransportRule.mean S hr' hG' at hPt
  subst hPt
  have hnk : n ≤ S.k := Nat.le_of_succ_le hn
  set y := (S.cells (n + 1) hn).cubeOf x with hy
  have hs : (S.cells (n + 1) hn).side = S.L ^ (n + 1) := S.cells_side _ hn
  -- the two cells of the bond at the cell of `x` lie in `W`
  have hcells : S.bondCells hn ((0 : Fin 4), y) ⊆ W := fun z hz => by
    have h1 : Cubes.Near 1 y ((S.cells (n + 1) hn).cubeOf z) := by
      rcases Scales.mem_bondCells.1 hz with h | h
      · rw [h]; exact Cubes.near_refl _ _
      · rw [h]
        have h2 := RetainedSmallField.dinf_add_nsmul_unit_le y 1 (0 : Fin 4)
        rwa [one_smul] at h2
    have h2 := near_cubeOf_iff_dinf_centre_le.1 h1
    have h3 := near_cubeOf_iff_dinf_centre_le.1 (Cubes.near_refl 0 ((S.cells (n + 1) hn).cubeOf z))
    have h4 := dinf_triangle x ((S.cells (n + 1) hn).centre ((S.cells (n + 1) hn).cubeOf z)) z
    rw [dinf_comm z] at h3
    refine hW z ?_
    rw [hs] at h2 h3
    omega
  obtain ⟨h1, h2⟩ := H hSL hmT hn ((0 : Fin 4), y) ha hac (fun z ν σ h => hP z ν σ (h.trans hcells)) ((S.cells n hnk).cubeOf x)
    (Or.inl (parent_cubeOf (Scales.cells_side_dvd_cells _ _ n.le_succ) x))
  have h3 : (TransportRule.mean S hr' hG').transport n hn (fieldAverage S hr' n hnk F) ((S.cells n hnk).cubeOf x) = 1 := by
    have h4 := hax hx
    rwa [TransportRule.chainStep_of_lt] at h4
  obtain ⟨a1, a2, a3⟩ := h2 X hX t ht htc hXn
  have h5 : (((TransportRule.mean S hr hG).transport n hn (fieldAverage S hr n hnk F) ((S.cells n hnk).cubeOf x) : G.carrier) : GLN) = 1 :=
    congrArg (Subtype.val) h3
  rw [h5, Units.val_one] at a2
  exact ⟨a1, a2, a3⟩

/-- The adjoint actions of `τ⁻¹w` and of its inverse are close to the identity if `τ` and `w` are close to `1`. -/
theorem norm_Ad_inv_mul_sub_le {τ w : GLN} {a b : ℝ} (ha : ‖(τ : Mat) - 1‖ ≤ a) (hb : ‖(w : Mat) - 1‖ ≤ b) (hab : a + b ≤ 1 / 16) (Z : Mat) :
    ‖Ad (τ⁻¹ * w) Z - Z‖ ≤ 8 * (a + b) * ‖Z‖ ∧ ‖Ad (τ⁻¹ * w)⁻¹ Z - Z‖ ≤ 8 * (a + b) * ‖Z‖ := by
  have ha0 := (norm_nonneg _).trans ha
  have hb0 := (norm_nonneg _).trans hb
  have hinv : ∀ (g : GLN) {δ : ℝ}, ‖(g : Mat) - 1‖ ≤ δ → δ ≤ 1 / 8 → ‖((g⁻¹ : GLN) : Mat) - 1‖ ≤ 8 / 7 * δ := fun g δ h hδ => by
    have hδ0 := (norm_nonneg _).trans h
    refine (DirectAction.norm_inv_sub_one_le g (by linarith only [hδ]) h).trans ((div_le_iff₀ (by linarith only [hδ])).2 ?_)
    have h1 := mul_nonneg hδ0 (sub_nonneg.2 hδ)
    linarith only [h1]
  have hbd : ∀ (g : GLN) {δ : ℝ}, ‖(g : Mat) - 1‖ ≤ δ → ‖(g : Mat)‖ ≤ 1 + δ := fun g δ h => by
    have h1 := norm_add_le ((g : Mat) - 1) 1
    rw [sub_add_cancel] at h1
    linarith only [h1, h, opNorm_one_le (N := N)]
  set g : GLN := τ⁻¹ * w with hg
  have h1 : ‖(g : Mat) - 1‖ ≤ 2 * (a + b) := by
    have e1 : (g : Mat) - 1 = ((τ⁻¹ : GLN) : Mat) * ((w : Mat) - 1) + (((τ⁻¹ : GLN) : Mat) - 1) := by
      rw [hg, Units.val_mul, mul_sub, mul_one]; abel
    have h2 := hinv τ ha (by linarith only [hab, hb0])
    have h3 := hbd τ⁻¹ h2
    have h4 : ‖((τ⁻¹ : GLN) : Mat) * ((w : Mat) - 1)‖ ≤ (1 + 8 / 7 * a) * b := (norm_mul_le _ _).trans (mul_le_mul h3 hb (norm_nonneg _) (by positivity))
    have h5 : a * b ≤ 1 / 16 * b := mul_le_mul_of_nonneg_right (by linarith only [hab, hb0]) hb0
    rw [e1]
    refine (norm_add_le _ _).trans ?_
    linarith only [h2, h4, h5, ha0, hb0]
  have h2 := hinv g h1 (by linarith only [hab])
  have hs0 : 0 ≤ a + b := add_nonneg ha0 hb0
  constructor
  · refine (norm_Ad_sub_le g Z).trans ?_
    calc 2 * ‖(g : Mat) - 1‖ * ‖Z‖ * ‖((g⁻¹ : GLN) : Mat)‖ ≤ 2 * (2 * (a + b)) * ‖Z‖ * 2 := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 zero_le_two) (norm_nonneg _)) ?_ (norm_nonneg _) (by positivity)
          linarith only [hbd g⁻¹ h2, hab]
      _ = 8 * (a + b) * ‖Z‖ := by ring
  · refine (norm_Ad_sub_le g⁻¹ Z).trans ?_
    rw [inv_inv]
    calc 2 * ‖((g⁻¹ : GLN) : Mat) - 1‖ * ‖Z‖ * ‖(g : Mat)‖ ≤ 2 * (8 / 7 * (2 * (a + b))) * ‖Z‖ * (7 / 4) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 zero_le_two) (norm_nonneg _)) ?_ (norm_nonneg _) (by positivity)
          linarith only [hbd g h1, hab]
      _ = 8 * (a + b) * ‖Z‖ := by ring

end WilsonLoop

end CoreLean

end
