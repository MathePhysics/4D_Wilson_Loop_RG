module

public import CoreLean.WilsonLoop.Core.AdPositive
public import CoreLean.WilsonLoop.Core.GaugedMoveFamily
public import CoreLean.WilsonLoop.Core.PlainChainRecursion

/-!
# The outer blocks of an operation link

Core, `lem:chain-far`, the differences of the data. An outer bond
reads two blocks of its own scale and the determining blocks of its
endpoints in the given sequence. These need not have the same scale.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop.DomainSeq

open AverageHolo Blocks

variable {N : ℕ} [NeZero N] {G : GaugeGroup N} {S : Scales}
  {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} [NeZero R] [NeZero R']
  {D : DomainSeq S e he R} {D' : DomainSeq S e' he' R'}
  {W T : Finset (Site S.size)} {V : GField G S.size} {P U : Config N S.size}
  {A H : Form1 N S.size} {k : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
  {p : Site S.size → ℝ} {i : ℕ} {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)}

omit [NeZero N] [NeZero R] [NeZero R'] in
/-- Read a move in a unit up to one scale coarser, using the plaquettes
on the preceding layer. -/
theorem IsLayerMove.plainMove_patch {ρ t : ℝ}
    (h : D.IsLayerMove G W V.toConfig p A k P)
    (hρ : 0 ≤ ρ) (hV : D.PlaqDevLE W (ρ / (S.L : ℝ) ^ 2) V)
    (hT : T ⊆ W) (hΩ : T ⊆ D.Ω (i - 1)) (hi : i ≤ S.k)
    (hp : ∀ x ∈ T, p x ≤ 1 / 4 ∧ S.L * p x ≤ ρ)
    (hH : ∀ c ∈ bondsIn T, H c.1 c.2 ∈ G.lieC ∧ S.spacing i * ‖H c.1 c.2‖ ≤ t) :
    IsComplexMoveOn G ρ t (S.spacing i) T V A H k P := by
  have hL : 0 < (S.L : ℝ) := Nat.cast_pos.2 S.L_pos
  refine ⟨?_, fun c hc ↦ h.eq_gauge_moveC c (bondsIn_mono hT hc), ?_, hH,
    fun x _ ↦ (show G.complexified ≤ G.complexified ⊔ G.carrier from le_sup_left)
      (h.gauge_mem_complexified x),
    fun x hx ↦ norm_Ad_le_two_of_near ((h.norm_gauge_sub_one_le (hT hx)).trans (hp x hx).1)⟩
  · intro q hq
    have h₁ := hV (i - 1) (by omega) q (plaquettesIn_mono (subset_inter hT hΩ) hq)
    rcases i with _ | i
    · refine h₁.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      exact div_le_self hρ (one_le_pow₀ (Nat.one_le_cast.mpr S.L_pos))
    · rw [Nat.add_sub_cancel] at h₁
      refine h₁.trans_eq ?_
      rw [S.spacing_succ, mul_comm (S.L : ℝ), ← div_div, div_pow, div_mul_eq_mul_div]
      ring
  · intro c hc
    have hx := (mem_bondsIn.1 hc).1
    have hj : i - 1 ≤ D.toDomSeq.sc c.2 := (D.toDomSeq.mem_iff _ _).1 (hΩ hx)
    have hsp : S.spacing i ≤ S.L * D.spacingAt c.2 := by
      unfold spacingAt
      rw [← S.spacing_succ]
      exact S.spacing_monotone (by omega)
    refine ⟨h.mem_lieC _ _, (mul_le_mul_of_nonneg_right hsp (norm_nonneg _)).trans ?_⟩
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left
      (norm_le_pi_norm (fun μ ↦ A μ c.2) c.1) (D.spacingAt_pos _).le).trans
      (h.mul_norm_form_le (hT hx))) hL.le).trans (hp _ hx).2

omit [NeZero R'] in
/-- The condition number of the plain average in the outer patch follows
from the move of the plain data over the regular centre. -/
theorem plainLink_cond (hG : G.LieInput) {T' : Finset (Fin 4 × Site (S.cellNum i))}
    {Z : Data G S} {s : ℝ} {V₀ : Config N S.size}
    (h : G.IsMoveOn T' (Z.toComplex i) s
      (D.linkData (S.complexAverages V₀) 0 P i))
    (hs : s ≤ 1 / 8) (hb : b ∈ T') (hout : b ∉ D.layerBonds i hi) :
    let M := S.complexAverage i hi P b.1 b.2
    M ∈ G.complexified ⊔ G.carrier ∧ ‖M.val‖ * ‖(M⁻¹).val‖ ≤ 2 := by
  intro M
  obtain ⟨B, hB, _, heq⟩ := h b hb
  have hn := h.norm_mul_inv_sub_one_le (hs.trans (by norm_num)) hb
  rw [D.linkData_of_notMem hi hout, gaugedMove_zero] at heq hn
  let v := Z.toComplex i b.1 b.2
  have hv : v ∈ G.carrier := Subtype.property _
  constructor
  · rw [show M = expU (Complex.I • B) * v from heq]
    exact (G.complexified ⊔ G.carrier).mul_mem
      ((show G.complexified ≤ G.complexified ⊔ G.carrier from le_sup_left)
        (expU_mem_complexified hG hB))
      ((show G.carrier ≤ G.complexified ⊔ G.carrier from le_sup_right) hv)
  · refine norm_mul_norm_inv_le zero_le_two fun X ↦ ?_
    have h₁ := (norm_Ad_le_two_of_near (w := M * v⁻¹)
      (hn.trans (by linarith only [hs])) (Ad v X)).1
    rwa [← Ad_mul, inv_mul_cancel_right, G.opNorm_Ad hv] at h₁

omit [NeZero N] [NeZero R] [NeZero R'] in
/-- The input configurations of the first link coincide. -/
theorem plainInitial (hG : G.LieInput) (D : DomainSeq S e he R)
    (W : Finset (Site S.size)) (P : Config N S.size) :
    D.IsLayerMove G W P 0 0 1 P := by
  refine ⟨⟨fun c _ ↦ ?_, fun _ _ ↦ (G.lieCSubmodule hG).zero_mem,
    fun _ ↦ G.complexified.one_mem⟩, fun x _ ↦ ?_⟩
  · rw [smul_zero, moveC_zero, Config.gauge_one]
  · simp [← Pi.zero_def]

/-- The outer patch in `exists_plainLink_decay` from the incoming moves,
the plaquette bounds of their centres and the size of the chain field.
The cells of the given sequence at the two centres are read separately
from the bond cells. -/
theorem exists_plainOuterPatch [CompactSpace G.carrier] (hG : G.LieInput) (L : ℕ) :
    ∃ r K : ℝ, 0 < r ∧ 0 < K ∧ ∀ {S : Scales}, S.L = L → 11 ≤ S.L → 2 ≤ S.mT →
    ∀ {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} [NeZero R] [NeZero R']
      (D : DomainSeq S e he R) {D' : DomainSeq S e' he' R'},
    2 * S.L ≤ R * S.L ^ e →
    ∀ {W : Finset (Site S.size)} {P U V₀ : Config N S.size} {Z : Data G S}
      {V₁ V₂ : GField G S.size} {A₁ A₂ H F : Form1 N S.size}
      {k₁ k₂ w : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}
      {p₁ p₂ p : Site S.size → ℝ} {ρ₁ ρ₂ q t s : ℝ},
    D'.IsLayerMove G W V₁.toConfig p₁ A₁ k₁ P →
    D'.IsLayerMove G W V₂.toConfig p₂ A₂ k₂ U →
    D'.IsLayerMove G W P p F w U →
    0 ≤ q → q ≤ ρ₁ → q ≤ ρ₂ → q ≤ r →
    D'.PlaqDevLE W (q / (S.L : ℝ) ^ 2) V₁ → D'.PlaqDevLE W (q / (S.L : ℝ) ^ 2) V₂ →
    (∀ j, W ∩ D.Ω j ⊆ D'.Ω j) →
    (∀ x ∈ W, (p₁ x ≤ 1 / 4 ∧ S.L * p₁ x ≤ q) ∧ p₂ x ≤ 1 / 4 ∧ S.L * p₂ x ≤ q) →
    ∀ {i : ℕ} {hi : i ≤ S.k} {b : Fin 4 × Site (S.cellNum i)}
      {T : Finset (Fin 4 × Site (S.cellNum i))},
    G.IsMoveOn T (Z.toComplex i) s (D.linkData (S.complexAverages V₀) 0 P i) →
    s ≤ 1 / 8 → b ∈ T → b ∉ D.layerBonds i hi → b ∈ S.bondsMeeting i hi (D.Ω i) →
    t ≤ 1 / 16 → S.bondCells hi b ⊆ W → (∀ x ∈ S.bondCells hi b, S.L * p x ≤ t) →
    (∀ c ∈ bondsIn (S.bondCells hi b), H c.1 c.2 ∈ G.lieC ∧
      D.spacingAt c.2 * ‖H c.1 c.2‖ ≤ t / S.L) →
    (∀ x, x = (S.cells i hi).centre b.2 ∨ x = (S.cells i hi).centre (b.2 + unit _ b.1) →
      let j := D.toDomSeq.sc x
      let g := S.cells j (D.toDomSeq.sc_le x)
      let B := g.sites (g.cubeOf x)
      B ⊆ W ∧ ∃ a : ℝ, 0 ≤ a ∧ a ≤ r ∧ K * a ≤ t / 2 ∧
        ∀ c ∈ bondsIn B, H c.1 c.2 ∈ G.lieC ∧ D.spacingAt c.2 * ‖H c.1 c.2‖ ≤ a) →
    D.PlainOuterPatch G P U H hi b ρ₁ ρ₂ t := by
  obtain ⟨r, K, hr, hK, hg⟩ := exists_moveGauge_eq_expU hG L
  refine ⟨r, K, hr, hK, ?_⟩
  intro S hL h11 hm e e' R R' he he' _ _ D D' hRM W P U V₀ Z V₁ V₂ A₁ A₂ H F k₁ k₂ w
    p₁ p₂ p ρ₁ ρ₂ q t s h₁ h₂ h hq hq₁ hq₂ hqr hv₁ hv₂ hD hp i hi b T hd hs hb hout
    hmem ht hW hsize hH hblock
  have hL₁ : (1 : ℝ) ≤ S.L := Nat.one_le_cast.mpr S.L_pos
  have hL₀ := one_pos.trans_le hL₁
  have hΩ := D.bondCells_subset_Ω_pred_of_mem_bondsMeeting hRM hi hmem
  have hΩ' := (subset_inter hW hΩ).trans (hD _)
  have hsp {x} (hx : x ∈ S.bondCells hi b) : S.spacing i ≤ S.L * D.spacingAt x := by
    have hsc := (D.toDomSeq.mem_iff x (i - 1)).1 (hΩ hx)
    unfold spacingAt
    rw [← S.spacing_succ]
    exact S.spacing_monotone (by omega)
  have hp₁ := h₁.plainMove_patch hq hv₁ hW hΩ' hi (fun x hx ↦ (hp x (hW hx)).1)
    (H := 0) (t := 0) fun _ _ ↦ ⟨(G.lieCSubmodule hG).zero_mem, by simp⟩
  have hp₂ := h₂.plainMove_patch hq hv₂ hW hΩ' hi (fun x hx ↦ (hp x (hW hx)).2)
    (H := H) (t := t) (fun c hc ↦ by
      obtain ⟨hl, hn⟩ := hH c hc
      refine ⟨hl, (mul_le_mul_of_nonneg_right (hsp (mem_bondsIn.mp hc).1) (norm_nonneg _)).trans ?_⟩
      rw [mul_assoc]
      exact (le_div_iff₀' hL₀).1 hn)
  refine h.plainOuterPatch hG hW hL₁ ht ?_ (hp₁.mono subset_rfl hq₁ le_rfl)
    (hp₂.mono subset_rfl hq₂ le_rfl) ?_ (plainLink_cond hG hd hs hb hout).2
  · intro x hx
    have hj := (D'.toDomSeq.mem_iff x (i - 1)).1 (hΩ' hx)
    refine ⟨?_, hsize x hx⟩
    unfold spacingAt
    rw [← S.spacing_succ]
    exact S.spacing_monotone (by omega)
  · intro x hx
    obtain ⟨hcell, a, ha, har, hK', hB⟩ := hblock x hx
    let j := D.toDomSeq.sc x
    let g := S.cells j (D.toDomSeq.sc_le x)
    have hΩc : g.sites (g.cubeOf x) ⊆ D.Ω j :=
      D.isUnion_cells (D.toDomSeq.sc_le x) x (D.toDomSeq.mem_sc x)
    have hΩc' := ((subset_inter hcell hΩc).trans (hD j)).trans (D'.Ω_anti (Nat.sub_le j 1))
    have hmove := h₂.plainMove_patch hq hv₂ hcell hΩc' (D.toDomSeq.sc_le x)
      (fun y hy ↦ (hp y (hcell hy)).2) (H := H) (t := a) (fun c hc ↦ by
        have hle := (D.toDomSeq.mem_iff _ j).1 (hΩc (mem_bondsIn.mp hc).1)
        exact ⟨(hB c hc).1, (mul_le_mul_of_nonneg_right (S.spacing_monotone hle)
          (norm_nonneg _)).trans (hB c hc).2⟩)
    obtain ⟨l, hl, hn, heq⟩ := hg hL h11 hm D hRM ha har (g.mem_sites_cubeOf x)
      rfl (hmove.mono subset_rfl hqr le_rfl)
    exact ⟨l, hl, hn.trans hK', heq⟩

end CoreLean.WilsonLoop.DomainSeq

end
