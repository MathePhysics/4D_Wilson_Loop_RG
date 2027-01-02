module

public import CoreLean.WilsonLoop.Core.BoundaryBonds
public import CoreLean.WilsonLoop.Core.ChainFieldDecay
public import CoreLean.WilsonLoop.Core.PlainOperationPatch

/-!
# The outer patch of a link from the comparison before it

Core, `lem:chain-far`, "The differences of the data": near the outer bonds of a link the two configurations before the link differ by a small move which decays in the distance from the treated set, and so does the chain field. Then the data at the outer bonds satisfy the conditions of an outer patch, with a number which is small and decays at the same rate.

## Main statements

* `DomainSeq.exists_plainStep_patch`: **the outer patch with its decay**.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.DomainSeq

open AverageHolo Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **The outer patch with its decay** (Core, `lem:chain-far`, "The differences of the data"): there are `c > 0` and `K ≥ 1`, depending on `G`, `L`, `ρ₁`, and `ρ₂` only, with the following property. On a set `E` let `P` and `U` be moves of gauge fields with small plaquettes, in the units of the preceding sequence `D''`, and let `U` be a move of `P` with the size `p`. At the sites of `E` let `p` and the chain field `H`, in the unit of the given sequence `D`, be at most `t₀ ≤ c`, and at most `A e^{-γr}` for every lower bound `r` of the distance of the site from `T`. Then an outer bond whose blocks, and the blocks of `D` at its ends, lie in `E` has an outer patch with a number `t` which is at most `ρ₁`, `ρ₂`, `1/16`, and `KA e^{-γr}` for every lower bound `r` of the distance of its first end from `T`. -/
theorem exists_plainStep_patch [CompactSpace G.carrier] (hG : G.LieInput) (L : ℕ) {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) :
    ∃ c K : ℝ, 0 < c ∧ 1 ≤ K ∧ ∀ {S : Scales}, S.L = L → 11 ≤ S.L → 2 ≤ S.mT → ∀ {e e' e₀ R R' R₀ : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {he₀ : e₀ ≤ S.mT} [NeZero R] [NeZero R'] [NeZero R₀] (D : DomainSeq S e he R) (D'' : DomainSeq S e' he' R') (D₀ : DomainSeq S e₀ he₀ R₀),
      2 * S.L ≤ R * S.L ^ e → (2 * S.L + 1) * S.L ≤ R₀ * S.L ^ e₀ → (∀ i, D.Ω i ⊆ D₀.Ω i) →
      ∀ {E T : Finset (Site S.size)} {P U V₀ : Config N S.size} {Z : Data G S} {V₁ V₂ : GField G S.size} {A₁ A₂ H F : Form1 N S.size} {k₁ k₂ w : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ} {p₁ p₂ p : Site S.size → ℝ} {q t₀ A γ s : ℝ},
      D''.IsLayerMove G E V₁.toConfig p₁ A₁ k₁ P → D''.IsLayerMove G E V₂.toConfig p₂ A₂ k₂ U → D''.IsLayerMove G E P p F w U → 0 ≤ q → q ≤ c → D''.PlaqDevLE E (q / (S.L : ℝ) ^ 2) V₁ → D''.PlaqDevLE E (q / (S.L : ℝ) ^ 2) V₂ → (∀ j, E ∩ D.Ω j ⊆ D''.Ω j) →
      (∀ x ∈ E, (p₁ x ≤ 1 / 4 ∧ S.L * p₁ x ≤ q) ∧ p₂ x ≤ 1 / 4 ∧ S.L * p₂ x ≤ q) → 0 ≤ t₀ → t₀ ≤ c → 0 ≤ A → 0 ≤ γ → γ ≤ 1 →
      (∀ x ∈ E, p x ≤ t₀ ∧ ∀ r : ℝ, (∀ v ∈ T, r ≤ D₀.siteDist x v) → p x ≤ A * Real.exp (-(γ * r))) →
      (∀ b ∈ bondsIn E, H b.1 b.2 ∈ G.lieC ∧ D.spacingAt b.2 * ‖H b.1 b.2‖ ≤ t₀ ∧ ∀ r : ℝ, (∀ v ∈ T, r ≤ D₀.siteDist b.2 v) → D.spacingAt b.2 * ‖H b.1 b.2‖ ≤ A * Real.exp (-(γ * r))) →
      s ≤ 1 / 8 → ∀ {i : ℕ} {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)}, b ∉ D.layerBonds i hi → b ∈ S.bondsMeeting i hi (D.Ω i) → S.bondCells hi b ⊆ E →
      (∀ x, x = (S.cells i hi).centre b.2 ∨ x = (S.cells i hi).centre (b.2 + unit _ b.1) → (S.cells (D.toDomSeq.sc x) (D.toDomSeq.sc_le x)).sites ((S.cells (D.toDomSeq.sc x) (D.toDomSeq.sc_le x)).cubeOf x) ⊆ E) →
      G.IsMoveOn {b} (Z.toComplex i) s (D.linkData (S.complexAverages V₀) 0 P i) → ∀ r : ℝ, (∀ v ∈ T, r ≤ D₀.siteDist ((S.cells i hi).centre b.2) v) →
      ∃ t : ℝ, 0 ≤ t ∧ t ≤ ρ₁ ∧ t ≤ ρ₂ ∧ t ≤ 1 / 16 ∧ t ≤ K * A * Real.exp (-(γ * r)) ∧ D.PlainOuterPatch G P U H hi b ρ₁ ρ₂ t := by
  obtain ⟨r₀, K₀, hr₀, hK₀, patch⟩ := exists_plainOuterPatch (N := N) hG L
  obtain ⟨Kt, hKt⟩ : ∃ Kt : ℝ, Kt = 2 * K₀ + L ^ 2 + 1 := ⟨_, rfl⟩
  have hL₂ : (0 : ℝ) ≤ (L : ℝ) ^ 2 := sq_nonneg _
  have hKt₁ : 1 ≤ Kt := by linarith only [hKt, hK₀, hL₂]
  have hKt₀ : 0 < Kt := zero_lt_one.trans_le hKt₁
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, κ = 8 * L ^ 2 + 4 * L := ⟨_, rfl⟩
  have hκ₀ : 0 ≤ κ := by rw [hκ]; positivity
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = min (min ρ₁ ρ₂) (1 / 16) := ⟨_, rfl⟩
  have hm₀ : 0 < m := by rw [hm]; positivity
  refine ⟨min (min ρ₁ ρ₂) (min r₀ (m / Kt)), Kt * Real.exp κ, by positivity, one_le_mul_of_one_le_of_one_le hKt₁ (Real.one_le_exp hκ₀), ?_⟩
  intro S hS h11 hmT e e' e₀ R R' R₀ he he' he₀ _ _ _ D D'' D₀ hRM hRM₀ hD E T P U V₀ Z V₁ V₂ A₁ A₂ H F k₁ k₂ w p₁ p₂ p q t₀ A γ s h₁ h₂ h hq hqc hv₁ hv₂ hΩ hp₁₂ ht₀ ht₀c hA hγ hγ₁ hp hH hs i hi b hbD hmeet hbE hblock hmv r hr
  subst hS
  have hL₁ : (1 : ℝ) ≤ S.L := Nat.one_le_cast.2 S.L_pos
  have hL₀ : (0 : ℝ) < S.L := zero_lt_one.trans_le hL₁
  have hLL : (S.L : ℝ) ≤ (S.L : ℝ) ^ 2 := by rw [sq]; exact le_mul_of_one_le_left hL₀.le hL₁
  simp only [le_min_iff] at hqc ht₀c
  obtain ⟨⟨hq₁, hq₂⟩, hqr, -⟩ := hqc
  obtain ⟨-, htr, htm⟩ := ht₀c
  -- the distance of the sites of the blocks from the first end
  obtain ⟨y, hy⟩ : ∃ y : Site S.size, y = (S.cells i hi).centre b.2 := ⟨_, rfl⟩
  rw [← hy] at hr
  have hyb : y ∈ S.bondCells hi b := hy ▸ S.centre_mem_bondCells_left hi b
  have hpred : S.bondCells hi b ⊆ D.Ω (i - 1) := D.bondCells_subset_Ω_pred_of_mem_bondsMeeting hRM hi hmeet
  have hsc : i - 1 ≤ D₀.toDomSeq.sc y := (D₀.toDomSeq.mem_iff y (i - 1)).1 (hD _ (hpred hyb))
  have hpow : S.L ^ i ≤ S.L * S.L ^ D₀.toDomSeq.sc y := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right S.L_pos (by omega)
  have hdist {x : Site S.size} (hx : x ∈ S.bondCells hi b) : D₀.siteDist y x ≤ 8 * (S.L : ℝ) ^ 2 := by
    have h₃ : dinf y x ≤ (2 * S.L) * S.L ^ D₀.toDomSeq.sc y := (Scales.dinf_le_two_mul_of_mem_bondCells (S := S) hyb hx).trans (by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 hpow)
    have h₄ := D₀.siteDist_le_of_dinf_le (c := 2 * S.L) hRM₀ h₃
    push_cast at h₄
    linarith only [h₄]
  have hcell {x z : Site S.size} (hz : z ∈ (S.cells (D.toDomSeq.sc x) (D.toDomSeq.sc_le x)).sites ((S.cells (D.toDomSeq.sc x) (D.toDomSeq.sc_le x)).cubeOf x)) : D₀.siteDist x z ≤ 4 * S.L := by
    have hj : D.toDomSeq.sc x ≤ D₀.toDomSeq.sc x := (D₀.toDomSeq.mem_iff x _).1 (hD _ (D.toDomSeq.mem_sc x))
    have h₃ : dinf x z ≤ 1 * S.L ^ D₀.toDomSeq.sc x := by
      have h₄ : dinf x z ≤ (0 + 1) * (S.cells (D.toDomSeq.sc x) (D.toDomSeq.sc_le x)).side := CubeGrid.dinf_le_of_near (g := S.cells (D.toDomSeq.sc x) (D.toDomSeq.sc_le x)) (r := 0) (by rw [CubeGrid.mem_sites.1 hz]; exact Cubes.near_refl 0 _)
      rw [zero_add] at h₄
      exact h₄.trans (Nat.mul_le_mul_left 1 (Nat.pow_le_pow_right S.L_pos hj))
    have h₄ := D₀.siteDist_le_of_dinf_le (c := 1) (le_trans (Nat.mul_le_mul_right _ (by have := S.L_pos; omega)) hRM₀) h₃
    push_cast at h₄
    linarith only [h₄]
  -- the number of the patch
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = min t₀ (A * (Real.exp κ * Real.exp (-(γ * r)))) := ⟨_, rfl⟩
  have ha₀ : 0 ≤ a := by rw [ha]; exact le_min ht₀ (by positivity)
  have hat : a ≤ t₀ := by rw [ha]; exact min_le_left _ _
  have haA : a ≤ A * (Real.exp κ * Real.exp (-(γ * r))) := by rw [ha]; exact min_le_right _ _
  have hle {u : ℝ} {x : Site S.size} (hx : D₀.siteDist y x ≤ κ) (h₃ : u ≤ t₀) (h₄ : ∀ r' : ℝ, (∀ v ∈ T, r' ≤ D₀.siteDist x v) → u ≤ A * Real.exp (-(γ * r'))) : u ≤ a := by
    rw [ha]
    refine le_min h₃ ((h₄ (r - κ) fun v hv ↦ ?_).trans (mul_le_mul_of_nonneg_left ?_ hA))
    · linarith only [hr v hv, D₀.siteDist_triangle y x v, hx]
    · rw [← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have h₅ : γ * κ ≤ 1 * κ := mul_le_mul_of_nonneg_right hγ₁ hκ₀
      linarith only [h₅, show -(γ * (r - κ)) = γ * κ + -(γ * r) by ring]
  have hκ₁ : 8 * (S.L : ℝ) ^ 2 ≤ κ := by rw [hκ]; linarith only [hL₀]
  have hKta : Kt * a ≤ m := (mul_le_mul_of_nonneg_left (hat.trans htm) hKt₀.le).trans_eq (mul_div_cancel₀ m hKt₀.ne')
  rw [hm, le_min_iff, le_min_iff] at hKta
  have hL₂a : (S.L : ℝ) ^ 2 * a ≤ Kt * a := mul_le_mul_of_nonneg_right (by linarith only [hKt, hK₀]) ha₀
  have hLa : (S.L : ℝ) * a ≤ Kt * a := (mul_le_mul_of_nonneg_right hLL ha₀).trans hL₂a
  have hKa : K₀ * a ≤ Kt * a / 2 := by
    have h₃ : 0 ≤ ((S.L : ℝ) ^ 2 + 1) * a := by positivity
    have h₄ : Kt * a = 2 * (K₀ * a) + ((S.L : ℝ) ^ 2 + 1) * a := by rw [hKt]; ring
    linarith only [h₃, h₄]
  refine ⟨Kt * a, mul_nonneg hKt₀.le ha₀, hKta.1.1, hKta.1.2, hKta.2, ?_, ?_⟩
  · calc Kt * a ≤ Kt * (A * (Real.exp κ * Real.exp (-(γ * r)))) := mul_le_mul_of_nonneg_left haA hKt₀.le
      _ = Kt * Real.exp κ * A * Real.exp (-(γ * r)) := by ring
  refine patch rfl h11 hmT D (D' := D'') hRM (W := E) (Z := Z) (V₁ := V₁) (V₂ := V₂) (T := {b}) (q := q) (s := s) h₁ h₂ h hq hq₁ hq₂ hqr hv₁ hv₂ hΩ hp₁₂ hmv hs (mem_singleton_self b) hbD hmeet hKta.2 hbE (fun x hx ↦ ?_) (fun c hc ↦ ?_) fun x hx ↦ ?_
  · exact (mul_le_mul_of_nonneg_left (hle ((hdist hx).trans hκ₁) (hp x (hbE hx)).1 (hp x (hbE hx)).2) hL₀.le).trans hLa
  · obtain ⟨g₁, g₂, g₃⟩ := hH c (bondsIn_mono hbE hc)
    refine ⟨g₁, (le_div_iff₀' hL₀).2 ((mul_le_mul_of_nonneg_left (hle ((hdist (mem_bondsIn.1 hc).1).trans hκ₁) g₂ g₃) hL₀.le).trans hLa)⟩
  · have hxb : x ∈ S.bondCells hi b := by
      rcases hx with rfl | rfl
      · exact S.centre_mem_bondCells_left hi b
      · exact S.centre_mem_bondCells_right hi b
    refine ⟨hblock x hx, a, ha₀, hat.trans htr, hKa, fun c hc ↦ ?_⟩
    obtain ⟨g₁, g₂, g₃⟩ := hH c (bondsIn_mono (hblock x hx) hc)
    have h₃ := D₀.siteDist_triangle y x c.2
    have h₄ := hcell (mem_bondsIn.1 hc).1
    exact ⟨g₁, hle (by rw [hκ]; linarith only [h₃, h₄, hdist hxb]) g₂ g₃⟩

end CoreLean.WilsonLoop.DomainSeq

end
