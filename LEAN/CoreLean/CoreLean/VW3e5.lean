module

public import CoreLean.VW3d4
public import CoreLean.VW3e4

@[expose] public section

/-! # `lem:vertex-walks`, terms (e): the families `ℒ^{μ,λ}_□`, `ℒ^{0,λ}_□`

BALABAN_CORE.tex, proof of `lem:vertex-walks`, terms of one cube (e) (l. 10195–10199): `ℒ^{0,λ}_□λ = ½k₀` and
`ℒ^{μ,λ}_□λ = ½k_μ` at `(A₂, λ₂) = (0, h_□²λ)`, from fields with their Laplacians (`0`-forms) to sources, with
`p = −2` and `p = −3`; (W2) as for the terms with `A` (`VW3e4`).
* `hhL_add`, `hhL_smul`, `hhL_reads`, `hhL_gauge`, `fieldLap_nonneg`, `kV_k0V_zero_near_l`;
* `LmuLL`, `L0LL`, `LmuL_family`, `L0L_family`. -/

open scoped Matrix.Norms.L2Operator
open Complex

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SequenceOperators SFBounds SmallFieldBlocks
  Transports

variable {N : ℕ} [NeZero N] {S : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]

omit [NeZero N] in
lemma hhL_add (q : Cube S hM hR) (l l' : Fine → Mat) : hhL hD q (l + l') = hhL hD q l + hhL hD q l' := by
  simp only [hhL, map_add]

omit [NeZero N] in
lemma hhL_smul (q : Cube S hM hR) (c : ℂ) (l : Fine → Mat) : hhL hD q (c • l) = c • hhL hD q l := by
  simp only [hhL, map_smul]

omit [NeZero N] in
open Classical in
lemma hhL_reads (q : Cube S hM hR) (β : ℝ) (f : Fine → Mat) :
    hhL hD q f = hhL hD q ((fieldLapKind (N := N) (S := S) β).rest (enl q 4) f) := by
  funext z
  change ((hWDir S hM hR hD q z : ℝ) : ℂ) • (((hWDir S hM hR hD q z : ℝ) : ℂ) • f z) =
    ((hWDir S hM hR hD q z : ℝ) : ℂ) • (((hWDir S hM hR hD q z : ℝ) : ℂ) • (if z ∈ enl q 4 then f z else 0))
  split_ifs with hz
  · rfl
  · simp [hWDir_zero_of_not_mem hD hz]

omit [NeZero N] in
lemma hhL_gauge (q : Cube S hM hR) (β : ℝ) (u : Fine → GLN) (f : Fine → Mat) :
    hhL hD q ((fieldLapKind (N := N) (S := S) β).act u f) = AdF0 u (hhL hD q f) := by
  funext z
  change ((hWDir S hM hR hD q z : ℝ) : ℂ) • (((hWDir S hM hR hD q z : ℝ) : ℂ) • Ad (u z) (f z)) =
    Ad (u z) (((hWDir S hM hR hD q z : ℝ) : ℂ) • (((hWDir S hM hR hD q z : ℝ) : ℂ) • f z))
  rw [Ad_smul, Ad_smul]

lemma fieldLap_nonneg (U : Config N (SequenceAverages.N0 S)) (β : ℝ) (f : Fine → Mat) (y : Bp S) :
    0 ≤ (fieldLapKind (N := N) (S := S) β).blk U f y :=
  (field_nonneg U β (fun _ : Fin 1 => f) y).trans (lapField_le U β f y)

omit [NeZero N] in
lemma AdF1_zero (u : Fine → GLN) : AdF1 u (0 : Form1 N (SequenceAverages.N0 S)) = 0 := by
  funext μ z; simp [AdF1, Ad]

omit [NeZero N] in
/-- `k_μ` and `k₀` vanish at `x` when `A₂ = 0` and `λ₂` vanishes within `4` of `x`. -/
lemma kV_k0V_zero_near_l (a : ℂ) (U : Config N (SequenceAverages.N0 S)) (l : Fine → Mat)
    (K : Form2 N (SequenceAverages.N0 S)) (ψ : Form0 N (SequenceAverages.N0 S)) (p : Form1 N (SequenceAverages.N0 S))
    (x : Fine) (hl : ∀ z, Blocks.dinf z x ≤ 4 → l z = 0) :
    (∀ μ, kV a U 0 l K ψ p μ x = 0) ∧ k0V a U 0 l K ψ p x = 0 := by
  have h00 : ∀ μ, kV a U 0 l K ψ p μ x = kV a U 0 0 K ψ p μ x := fun μ =>
    kV_congr a (fun _ _ _ => rfl) (fun _ _ _ => rfl) hl (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl) μ
  have h01 : k0V a U 0 l K ψ p x = k0V a U 0 0 K ψ p x :=
    k0V_congr a (fun _ _ _ => rfl) (fun _ _ _ => rfl) hl (fun _ _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ _ => rfl)
  have z1 : (0 : Form1 N (SequenceAverages.N0 S)) = (0 : ℂ) • (0 : Form1 N (SequenceAverages.N0 S)) := by simp
  have z0 : (0 : Form0 N (SequenceAverages.N0 S)) = (0 : ℂ) • (0 : Form0 N (SequenceAverages.N0 S)) := by simp
  refine ⟨fun μ => ?_, ?_⟩
  · rw [h00, z1, z0, kV_smul, zero_smul]
  · rw [h01, z1, z0, k0V_smul, zero_smul]

/-- `ℒ^{μ,λ}_□` as a linear map. -/
def LmuLL (q : Cube S hM hR) (Φ : Quad S N) (μ : Fin 4) : (Fine → Mat) →ₗ[ℂ] (Fine → Mat) where
  toFun l := LmuL hD q Φ l μ
  map_add' l l' := by
    funext x
    have h := kV_add (PairConcrete.aC S) Φ.U Φ.K Φ.ψ Φ.p 0 0 (hhL hD q l) (hhL hD q l') μ x
    rw [add_zero] at h
    simp only [LmuL, Pi.add_apply, Pi.smul_apply, hhL_add, h, smul_add]
  map_smul' c l := by
    funext x
    have h := kV_smul (PairConcrete.aC S) Φ.U Φ.K Φ.ψ Φ.p c 0 (hhL hD q l) μ x
    rw [smul_zero] at h
    simp only [LmuL, Pi.smul_apply, hhL_smul, h, RingHom.id_apply, smul_comm (1 / 2 : ℂ) c]

/-- `ℒ^{0,λ}_□` as a linear map. -/
def L0LL (q : Cube S hM hR) (Φ : Quad S N) : (Fine → Mat) →ₗ[ℂ] (Fine → Mat) where
  toFun l := L0L hD q Φ l
  map_add' l l' := by
    funext x
    have h := k0V_add (PairConcrete.aC S) Φ.U Φ.K Φ.ψ Φ.p 0 0 (hhL hD q l) (hhL hD q l') x
    rw [add_zero] at h
    simp only [L0L, Pi.add_apply, Pi.smul_apply, hhL_add, h, smul_add]
  map_smul' c l := by
    funext x
    have h := k0V_smul (PairConcrete.aC S) Φ.U Φ.K Φ.ψ Φ.p c 0 (hhL hD q l) x
    rw [smul_zero] at h
    simp only [L0L, Pi.smul_apply, hhL_smul, h, RingHom.id_apply, smul_comm (1 / 2 : ℂ) c]

include hD in
/-- **The family `ℒ^{μ,λ}_□`** on `𝔔^γ_v`, from fields with their Laplacians to sources, `p = −2`. -/
theorem LmuL_family {G : GaugeGroup N} (hG : G.LieInput) {c : ℝ} (hc : 640 * c ≤ 1) (hM3 : 3 ≤ S.mM)
    (hRM3 : 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hL4 : 4 ≤ S.L) (RW : ℕ) (β : ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW)
    (hω : ∀ q, (ω q).cubes = [(q.1, 0)]) (μ : Fin 4) :
    IsWalkFamily G (fieldLapKind β) sourceKind (QvT (hM := hM) (hR := hR) (N := N) G c γ β)
      (Real.exp (δ * (4 * S.L * (3 + (S.L : ℝ) ^ 2))) * (C0A S * γ)) (-2) δ ω
      (fun _ => Real.exp (δ * (4 * S.L * (3 + (S.L : ℝ) ^ 2))) * (C0A S * γ))
      (fun q Φ => LinearMap.toContinuousLinearMap (LmuLL hD q.1 Φ μ)) := by
  have hb : 0 ≤ C0A S * γ := by unfold C0A; have := cpuL_nonneg S; positivity
  refine oneCube_family_near (fieldLapKind β) sourceKind _ Subtype.val Subtype.val_injective ω hω _ hb (-2) hδ
    (fun U f y => fieldLap_nonneg U β f y) (fun q Φ _ f => ?_) (fun q Φ _ f y hy => ?_)
    (fun q Φ hΦ f y hy M hM => ?_) (fun q Φ Φ' hEq => ?_) (fun q U v _ => ?_) (fun q Φ u _ _ _ f => ?_)
  · show LmuL hD q.1 Φ f μ = LmuL hD q.1 Φ ((fieldLapKind β).rest (enl q.1 4) f) μ
    simp only [LmuL]; rw [← hhL_reads hD q.1 β f]
  · refine le_antisymm (supSet_le _ _ le_rfl fun x hx => ?_) (supSet_nonneg _ _)
    have hz := (kV_k0V_zero_near_l (PairConcrete.aC S) Φ.U (hhL hD q.1 f) Φ.K Φ.ψ Φ.p x fun z hz =>
      hh_zero hD q.1 f (far_ball_zero hD q.2 y hy hx hz)).1 μ
    show ‖fun _ : Unit => LmuL hD q.1 Φ f μ x‖ ≤ 0
    simp [LmuL, hz]
  · have hQ := hΦ q.1 0 q.2 (Nat.zero_le _) subset_rfl
    unfold QvT at hQ
    rw [if_pos rfl] at hQ
    have hy9 : y.1 ∈ enl q.1 9 := enl4_sub_enl9 hy
    have hM0 : 0 ≤ M := (fieldLap_nonneg Φ.U β f y).trans
      (hM y hy ((dist_single_self (hω q) hy9).trans (by positivity)))
    exact LmuL_bound hD hG hc hM3 hRM3 hL4 q.2 hQ.1 hγ hQ.2 f hy hM0
      (fun y' hy' hd => hM y' hy' ((dist_single_le (hω q) hy9 y'.1).trans hd)) μ
  · refine ContinuousLinearMap.ext fun f => funext fun x => ?_
    show LmuL hD q.1 Φ f μ x = LmuL hD q.1 Φ' f μ x
    simp only [LmuL, Pi.smul_apply]
    rcases near_or_far hD q.1 x with hn | hf
    · obtain ⟨hU, hK, hψ, hp⟩ := agree_of_eqOn hEq hn
      rw [kV_congr _ hU (fun _ _ _ => rfl) (fun _ _ => rfl) hK hψ hp μ]
    · have hl : ∀ z, Blocks.dinf z x ≤ 4 → hhL hD q.1 f z = 0 := fun z hz => hh_zero hD q.1 f (hf z hz)
      rw [(kV_k0V_zero_near_l _ Φ.U _ Φ.K Φ.ψ Φ.p x hl).1 μ, (kV_k0V_zero_near_l _ Φ'.U _ Φ'.K Φ'.ψ Φ'.p x hl).1 μ]
  · refine WalkLocal.triple_linear_family_analyticAt fun f => ?_
    obtain ⟨hK, hψ, hp⟩ := move_data_analytic v
    have h := (CoreLean.WalkLocal.vertex_weak_analytic (PairConcrete.aC S) (V := fun z => (Quad.move U z).U)
      (A := fun _ => 0) (l := fun _ => hhL hD q.1 f) (K := fun z => z.2.1) (ψ := fun z => z.2.2.1)
      (p := fun z => z.2.2.2) (q := v) (CoreLean.WalkFamilies.move_val_analyticAt U v) (fun _ _ => analyticAt_const)
      (fun _ => analyticAt_const) hK hψ hp).2
    exact (analyticAt_pi_iff.1 h μ).const_smul (c := (1 / 2 : ℂ))
  · funext x
    have hg := kV_gauge (PairConcrete.aC S) u (U := Φ.U) (A := 0) (l := hhL hD q.1 f) (K := Φ.K) (ψ := Φ.ψ)
      (p := Φ.p) μ x
    rw [AdF1_zero] at hg
    show (1 / 2 : ℂ) • kV (PairConcrete.aC S) (Φ.U.gauge u) 0 (hhL hD q.1 ((fieldLapKind β).act u f))
      (AdF2 u Φ.K) (AdF0 u Φ.ψ) (AdF1 u Φ.p) μ x = Ad (u x) ((1 / 2 : ℂ) • kV (PairConcrete.aC S) Φ.U 0
        (hhL hD q.1 f) Φ.K Φ.ψ Φ.p μ x)
    rw [hhL_gauge, hg, Ad_smul]

include hD in
/-- **The family `ℒ^{0,λ}_□`** on `𝔔^γ_v`, from fields with their Laplacians to sources, `p = −3`. -/
theorem L0L_family {G : GaugeGroup N} (hG : G.LieInput) {c : ℝ} (hc : 640 * c ≤ 1) (hM3 : 3 ≤ S.mM)
    (hRM3 : 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (hL4 : 4 ≤ S.L) (RW : ℕ) (β : ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW)
    (hω : ∀ q, (ω q).cubes = [(q.1, 0)]) :
    IsWalkFamily G (fieldLapKind β) sourceKind (QvT (hM := hM) (hR := hR) (N := N) G c γ β)
      (Real.exp (δ * (4 * S.L * (3 + (S.L : ℝ) ^ 2))) * (C0L S * γ)) (-3) δ ω
      (fun _ => Real.exp (δ * (4 * S.L * (3 + (S.L : ℝ) ^ 2))) * (C0L S * γ))
      (fun q Φ => LinearMap.toContinuousLinearMap (L0LL hD q.1 Φ)) := by
  have hb : 0 ≤ C0L S * γ := by
    unfold C0L CR; have := cpuL_nonneg S; have := Cpu_nonneg S.L; have := Csec_nonneg; positivity
  refine oneCube_family_near (fieldLapKind β) sourceKind _ Subtype.val Subtype.val_injective ω hω _ hb (-3) hδ
    (fun U f y => fieldLap_nonneg U β f y) (fun q Φ _ f => ?_) (fun q Φ _ f y hy => ?_)
    (fun q Φ hΦ f y hy M hM => ?_) (fun q Φ Φ' hEq => ?_) (fun q U v _ => ?_) (fun q Φ u _ _ _ f => ?_)
  · show L0L hD q.1 Φ f = L0L hD q.1 Φ ((fieldLapKind β).rest (enl q.1 4) f)
    simp only [L0L]; rw [← hhL_reads hD q.1 β f]
  · refine le_antisymm (supSet_le _ _ le_rfl fun x hx => ?_) (supSet_nonneg _ _)
    have hz := (kV_k0V_zero_near_l (PairConcrete.aC S) Φ.U (hhL hD q.1 f) Φ.K Φ.ψ Φ.p x fun z hz =>
      hh_zero hD q.1 f (far_ball_zero hD q.2 y hy hx hz)).2
    show ‖fun _ : Unit => L0L hD q.1 Φ f x‖ ≤ 0
    simp [L0L, hz]
  · have hQ := hΦ q.1 0 q.2 (Nat.zero_le _) subset_rfl
    unfold QvT at hQ
    rw [if_pos rfl] at hQ
    have hy9 : y.1 ∈ enl q.1 9 := enl4_sub_enl9 hy
    have hM0 : 0 ≤ M := (fieldLap_nonneg Φ.U β f y).trans
      (hM y hy ((dist_single_self (hω q) hy9).trans (by positivity)))
    exact L0L_bound hD hG hc hM3 hRM3 hL4 q.2 hQ.1 hγ hQ.2 f hy hM0
      (fun y' hy' hd => hM y' hy' ((dist_single_le (hω q) hy9 y'.1).trans hd))
  · refine ContinuousLinearMap.ext fun f => funext fun x => ?_
    show L0L hD q.1 Φ f x = L0L hD q.1 Φ' f x
    simp only [L0L, Pi.smul_apply]
    rcases near_or_far hD q.1 x with hn | hf
    · obtain ⟨hU, hK, hψ, hp⟩ := agree_of_eqOn hEq hn
      rw [k0V_congr _ hU (fun _ _ _ => rfl) (fun _ _ => rfl) hK hψ hp]
    · have hl : ∀ z, Blocks.dinf z x ≤ 4 → hhL hD q.1 f z = 0 := fun z hz => hh_zero hD q.1 f (hf z hz)
      rw [(kV_k0V_zero_near_l _ Φ.U _ Φ.K Φ.ψ Φ.p x hl).2, (kV_k0V_zero_near_l _ Φ'.U _ Φ'.K Φ'.ψ Φ'.p x hl).2]
  · refine WalkLocal.triple_linear_family_analyticAt fun f => ?_
    obtain ⟨hK, hψ, hp⟩ := move_data_analytic v
    have h := (CoreLean.WalkLocal.vertex_weak_analytic (PairConcrete.aC S) (V := fun z => (Quad.move U z).U)
      (A := fun _ => 0) (l := fun _ => hhL hD q.1 f) (K := fun z => z.2.1) (ψ := fun z => z.2.2.1)
      (p := fun z => z.2.2.2) (q := v) (CoreLean.WalkFamilies.move_val_analyticAt U v) (fun _ _ => analyticAt_const)
      (fun _ => analyticAt_const) hK hψ hp).1
    exact h.const_smul (c := (1 / 2 : ℂ))
  · funext x
    have hg := k0V_gauge (PairConcrete.aC S) u (U := Φ.U) (A := 0) (l := hhL hD q.1 f) (K := Φ.K) (ψ := Φ.ψ)
      (p := Φ.p) x
    rw [AdF1_zero] at hg
    show (1 / 2 : ℂ) • k0V (PairConcrete.aC S) (Φ.U.gauge u) 0 (hhL hD q.1 ((fieldLapKind β).act u f))
      (AdF2 u Φ.K) (AdF0 u Φ.ψ) (AdF1 u Φ.p) x = Ad (u x) ((1 / 2 : ℂ) • k0V (PairConcrete.aC S) Φ.U 0
        (hhL hD q.1 f) Φ.K Φ.ψ Φ.p x)
    rw [hhL_gauge, hg, Ad_smul]

end WalkFamilies
end CoreLean

end
