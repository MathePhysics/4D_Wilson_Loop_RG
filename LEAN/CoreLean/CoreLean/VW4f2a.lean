module

public import CoreLean.VW4e2
public import CoreLean.VW4f1

@[expose] public section

/-! # `lem:vertex-walks`(ii): `π` on the `0`-form of a source in divergence form

BALABAN_CORE.tex, proof of `lem:vertex-walks`(ii) (l. 10215). The core's objects are `𝔤^c`-valued; in Lean the
projection `π` onto `𝔤^c` is applied to the `0`-form `-(i/2)[ψ, h_□²λ]` of the term `𝒩_□λ` (d). Where the
transports along the shortest paths of `Δ̃(y)` lie in `G^c`, `π` commutes with them (`proj_Ad`), so that
`[(0, πf, 0)]_y ≤ √N [(0, f, 0)]_y` (`divKind_pimid_le`). At a configuration which is small on `□̃⁹`, with the
configuration `e^{iA''}U₀` there, `U₀^v = e^{iA}`, `v` and `e^{iA}` in `G`, `A''` in `𝔤^c`, the links in `□̃⁹` lie in
`G^c` (`smallCfg_link_mem`).
The term `𝒩'_□λ = (0, π(c[ψ, h_□²λ]), 0)` then forms a family with the constant of `𝒩_□` times `√N`
(`Np_family`, its bound from `N_bound` and `divKind_pimid_le`).
* `hol_mem_complexified`, `divKind_pimid_le`, `smallCfg_link_mem`, `val_mem_of_links`, `NpL`, `NpL_apply`,
  `Np_family`. -/

open scoped Matrix.Norms.L2Operator
open Complex

noncomputable section

namespace CoreLean
namespace WalkFamilies

open Lattices SeqDom SequenceAverages WalkBridge WalkLocal PartitionUnity SFBounds SequenceOperators SmallFieldBlocks Transports

variable {N : ℕ} [NeZero N] {S : SeqDom}

local notation "Fine" => Site (SequenceAverages.N0 S)
local notation "Mat" => Matrix (Fin N) (Fin N) ℂ
local notation "GLN" => (Matrix (Fin N) (Fin N) ℂ)ˣ

variable {G : GaugeGroup N} (hG : G.LieInput)

lemma hol_mem_complexified (U : Config N (SequenceAverages.N0 S)) (γ : List (Bond (SequenceAverages.N0 S)))
    (h : ∀ b ∈ γ, U.val b ∈ G.complexified) : U.hol γ ∈ G.complexified := by
  unfold Config.hol
  refine Subgroup.list_prod_mem (K := G.complexified) ?_
  intro g hg
  obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hg
  exact h b hb

/-- **`[(0, πf, 0)]_y ≤ √N[(0, f, 0)]_y`** where the transports near `y` lie in `G^c`. -/
theorem divKind_pimid_le (hLT : 10 < S.L ^ S.mT) (β : ℝ) (U : Config N (SequenceAverages.N0 S)) (y : Bp S)
    (hlink : ∀ b : Bond (SequenceAverages.N0 S), Blocks.dinf b.site y.1 < S.L ^ S.toDomSeq.sc y.1 →
      Blocks.dinf b.plus y.1 < S.L ^ S.toDomSeq.sc y.1 → U.val b ∈ G.complexified) (f : Fine → Mat) :
    (divKind (N := N) (S := S) β).blk U ((0 : Form2 N (SequenceAverages.N0 S)), piL hG S f,
      (0 : Form1 N (SequenceAverages.N0 S))) y ≤
    Real.sqrt N * (divKind (N := N) (S := S) β).blk U ((0 : Form2 N (SequenceAverages.N0 S)), f,
      (0 : Form1 N (SequenceAverages.N0 S))) y := by
  rw [divKind_psi_eq, divKind_psi_eq, mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (mul_pos (SequenceAverages.a0_pos S) (aB_pos S y)).le)
  rw [mul_add]
  refine add_le_add ?_ ?_
  · exact supSet_comp_le _ _ _ (Real.sqrt_nonneg _) fun x _ => by
      rw [norm_unit, norm_unit, piL_apply]
      exact WalkGSeries.norm_piProj_le hG _
  · refine Real.sSup_le ?_ (mul_nonneg (Real.sqrt_nonneg _) (localHolder_nonneg _ _ _ _))
    rintro t ⟨j, x, x', γ, hx, hx', hne, hγ, rfl⟩
    have hw : 0 ≤ ((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) :=
      Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (aB_pos S y).le) _
    have h1 : ((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) * ‖Ad (U.hol γ) (f x') - f x‖ ≤
        localHolder U β (fun _ : Unit => f) y :=
      le_csSup (localHolder_set_finite U β (fun _ : Unit => f) y).bddAbove ⟨(), x, x', γ, hx, hx', hne, hγ, rfl⟩
    have hx0 : Blocks.dinf x y.1 < S.L ^ S.toDomSeq.sc y.1 := hx
    have hx0' : Blocks.dinf x' y.1 < S.L ^ S.toDomSeq.sc y.1 := hx'
    have hb := path_in_cube (Blocks.DomSeq.sc_le _ _) hLT hγ hx0 hx0'
    have hpos : 0 < S.L ^ S.toDomSeq.sc y.1 := pow_pos S.Lpos _
    have hhol : U.hol γ ∈ G.complexified := hol_mem_complexified U γ fun b hbγ =>
      hlink b (by have := (hb b hbγ).1; omega) (by have := (hb b hbγ).2; omega)
    have he : Ad (U.hol γ) (piL hG S f x') - piL hG S f x = piProj hG (Ad (U.hol γ) (f x') - f x) := by
      rw [piL_apply, piL_apply, proj_sub', proj_Ad hG hhol]
    change ((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) * ‖Ad (U.hol γ) (piL hG S f x') - piL hG S f x‖ ≤ _
    rw [he]
    calc ((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) * ‖piProj hG (Ad (U.hol γ) (f x') - f x)‖
        ≤ ((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) * (Real.sqrt N * ‖Ad (U.hol γ) (f x') - f x‖) :=
          mul_le_mul_of_nonneg_left (WalkGSeries.norm_piProj_le hG _) hw
      _ = Real.sqrt N * (((Blocks.d1 x x' : ℝ) / aB S y) ^ (-β) * ‖Ad (U.hol γ) (f x') - f x‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)

/-- **The links of a small configuration lie in `G^c`** on the bonds of the set where it is small. -/
lemma smallCfg_link_mem (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN)) {j : ℕ}
    {Q : Set Fine} {U : Config N (SequenceAverages.N0 S)} {α α₁ : ℝ} (h : smallCfg G j Q U α α₁) (μ : Fin 4)
    (x : Fine) (hx : x ∈ Q) (hx' : x + unit _ μ ∈ Q) : U μ x ∈ G.complexified := by
  obtain ⟨U0, B, hUB, A, v, hv, hA, hB, hg, -⟩ := h
  have hcar := AverageHolo.carrier_le_complexified G hGc hconn
  have hE : expU (Complex.I • A μ x) ∈ G.complexified :=
    Subgroup.subset_closure ⟨A μ x, GaugeGroup.lie_subset_lieC (hA μ x), rfl⟩
  have hU0 : U0 μ x ∈ G.complexified := by
    have e : U0 μ x = (v x)⁻¹ * (U0.gauge v μ x) * v (x + unit _ μ) := by
      simp only [Config.gauge]
      group
    rw [e, hg μ x hx hx']
    exact G.complexified.mul_mem (G.complexified.mul_mem (G.complexified.inv_mem (hcar (hv x))) hE)
      (hcar (hv _))
  rw [hUB μ x hx hx']
  exact G.complexified.mul_mem (Subgroup.subset_closure ⟨B μ x, hB μ x, rfl⟩) hU0

/-- **The values of the bonds** with both ends in a set where the links lie in `G^c`. -/
lemma val_mem_of_links {Q : Set Fine} {U : Config N (SequenceAverages.N0 S)}
    (h : ∀ μ x, x ∈ Q → x + unit _ μ ∈ Q → U μ x ∈ G.complexified) (b : Bond (SequenceAverages.N0 S))
    (hs : b.site ∈ Q) (hp : b.plus ∈ Q) : U.val b ∈ G.complexified := by
  unfold Config.val
  unfold Bond.plus at hp
  split_ifs at hp ⊢ with hb
  · exact h _ _ hs hp
  · refine G.complexified.inv_mem (h _ _ hp ?_)
    rwa [sub_add_cancel]


section Np

variable {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R}
variable {ΩD : Set (Tor (ellT S.L S.mT))} (hD : GridDirichlet S hM hR ΩD) [Fact (S.IsWide ΩD)]

local notation "Dv" => Form2 N (SequenceAverages.N0 S) × Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S)

/-- **`𝒩'_□λ = (0, π(c[ψ, h_□²λ]), 0)`**. -/
def NpL (q : Cube S hM hR) (Φ : Quad S N) (c : ℂ) : (Fine → Mat) →ₗ[ℂ] Dv where
  toFun u := (0, fun x => piProj hG (c • brk (Φ.ψ x) (hhL hD q u x)), 0)
  map_add' u v := by
    refine Prod.ext (by simp) (Prod.ext (funext fun x => ?_) (by simp))
    simp only [Prod.snd_add, Prod.fst_add, Pi.add_apply, hhL_add, brk_add_right, smul_add, proj_add]
  map_smul' c' u := by
    refine Prod.ext (by simp) (Prod.ext (funext fun x => ?_) (by simp))
    simp only [Prod.smul_snd, Prod.smul_fst, Pi.smul_apply, hhL_smul, brk_smul_right, RingHom.id_apply,
      smul_comm c c', proj_smul]

lemma NpL_apply (q : Cube S hM hR) (Φ : Quad S N) (c : ℂ) (f : Fine → Mat) :
    (LinearMap.toContinuousLinearMap (NpL hG hD q Φ c)) f = ((0 : Form2 N (SequenceAverages.N0 S)),
      piL hG S (fun x => c • brk (Φ.ψ x) (hhL hD q f x)), (0 : Form1 N (SequenceAverages.N0 S))) := by
  rw [LinearMap.coe_toContinuousLinearMap']
  refine Prod.ext rfl (Prod.ext (funext fun x => ?_) rfl)
  change piProj hG (c • brk (Φ.ψ x) (hhL hD q f x)) = piL hG S (fun x => c • brk (Φ.ψ x) (hhL hD q f x)) x
  rw [piL_apply]

/-- **The family of `𝒩'_□`** with the constant of `𝒩_□` times `√N`. -/
theorem Np_family (hGc : IsClosed G.mats) (hconn : IsConnected (G.carrier : Set GLN)) {c : ℝ}
    (hM3 : 3 ≤ S.mM) (hLT : 10 < S.L ^ S.mT) (hRM3 : 8 * (S.L : ℝ) ^ 3 ≤ ((S.R * S.L ^ S.mM : ℕ) : ℝ)) (RW : ℕ)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) {γ : ℝ} (hγ : 0 ≤ γ) {δ : ℝ} (hδ : 0 ≤ δ) (cN : ℂ)
    (hFr : ∀ (q : Cube S hM hR) (Φ : Quad S N), (toDomainsDirichlet S hM hR hD).InD q → Φ ∈ QSmall G c 9 q →
      ∃ V : Config N (SequenceAverages.N0 S), (∀ μ x, x ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 →
        x + unit _ μ ∈ tcube S q.1 (cubeC hM hR (q := q)) 5 → V μ x = Φ.U μ x) ∧
        ∀ y : Bp S, VectorBlockTransports S V y 2)
    (ω : {q : Cube S hM hR // (toDomainsDirichlet S hM hR hD).InD q} → RWalk hD RW)
    (hω : ∀ q, (ω q).cubes = [(q.1, 0)]) :
    IsWalkFamily G (fieldKind β) (divKind β) (QvT (hM := hM) (hR := hR) (N := N) G c γ β)
      (Real.exp (δ * (4 * S.L * (1 + (S.L : ℝ) ^ 2))) * (Real.sqrt N * (‖cN‖ * commK S * (S.L : ℝ) ^ 2 * γ))) (-2) δ
      ω (fun _ => Real.exp (δ * (4 * S.L * (1 + (S.L : ℝ) ^ 2))) *
        (Real.sqrt N * (‖cN‖ * commK S * (S.L : ℝ) ^ 2 * γ)))
      (fun q Φ => LinearMap.toContinuousLinearMap (NpL hG hD q.1 Φ cN)) := by
  have hb : 0 ≤ Real.sqrt N * (‖cN‖ * commK S * (S.L : ℝ) ^ 2 * γ) := by
    unfold commK; have := three_le_Cpu S.L; positivity
  refine oneCube_family_near (fieldKind β) (divKind β) _ Subtype.val Subtype.val_injective ω hω _ hb (-2) hδ
    (fun U f y => field_nonneg U β (fun _ : Fin 1 => f) y) (fun q Φ _ f => ?_) (fun q Φ _ f y hy => ?_)
    (fun q Φ hΦ f y hy M hMy => ?_) (fun q Φ Φ₂ hEq => ?_) (fun q U v _ => ?_) (fun q Φ u hu _ _ f => ?_)
  · rw [NpL_apply, NpL_apply, ← hhF_reads hD q.1 β f]
  · rw [NpL_apply]
    refine divKind_vanish3 Φ.U β y _ (fun _ _ _ _ => rfl) (fun x hx => ?_) (fun _ _ _ => rfl)
    show piL hG S (fun x => cN • brk (Φ.ψ x) (hhL hD q.1 f x)) x = 0
    rw [piL_apply, show hhL hD q.1 f x = 0 from
      hh_zero hD q.1 f (cutoff_far_nbr (hD := hD) hM3 q.1 hy hx (dinf_self_le' x 1))]
    simpa [brk] using piProj_zero hG
  · have hQ := hΦ q.1 0 q.2 (Nat.zero_le _) subset_rfl
    unfold QvT at hQ
    rw [if_pos rfl] at hQ
    obtain ⟨V, hUV, hV⟩ := hFr q.1 Φ q.2 hQ.1
    obtain ⟨α, α₁, -, -, -, hsm⟩ := hQ.1
    have hy9 : y.1 ∈ enl q.1 9 := enl4_sub_enl9 hy
    have hM0 : 0 ≤ M := (field_nonneg Φ.U β (fun _ : Fin 1 => f) y).trans
      (hMy y hy ((dist_single_self (hω q) hy9).trans (by positivity)))
    have hN := N_bound hD hM3 hLT hRM3 q.2 Φ V hUV hV hβ0 hβ1 hγ hQ.2 cN f y hy hM0
      (fun y₂ hy₂ hd => hMy y₂ hy₂ ((dist_single_le (hω q) hy9 y₂.1).trans hd))
    have hlink : ∀ b : Bond (SequenceAverages.N0 S), Blocks.dinf b.site y.1 < S.L ^ S.toDomSeq.sc y.1 →
        Blocks.dinf b.plus y.1 < S.L ^ S.toDomSeq.sc y.1 → Φ.U.val b ∈ G.complexified := by
      intro b h1 h2
      have hpos : 0 < S.L ^ S.toDomSeq.sc y.1 := pow_pos S.Lpos _
      exact val_mem_of_links (fun μ x hx hx₂ => smallCfg_link_mem hGc hconn hsm μ x hx hx₂) b
        (in9_of_enl4 hD hM3 q.2 hy (by omega)) (in9_of_enl4 hD hM3 q.2 hy (by omega))
    rw [NpL_apply]
    refine (divKind_pimid_le hG hLT β Φ.U y hlink _).trans ?_
    have e : ((0 : Form2 N (SequenceAverages.N0 S)), (fun x => cN • brk (Φ.ψ x) (hhL hD q.1 f x)),
        (0 : Form1 N (SequenceAverages.N0 S))) = (LinearMap.toContinuousLinearMap (NopL hD q.1 Φ cN)) f :=
      (NopL_apply hD q.1 Φ cN f).symm
    rw [e]
    calc Real.sqrt N * (divKind β).blk Φ.U ((LinearMap.toContinuousLinearMap (NopL hD q.1 Φ cN)) f) y
        ≤ Real.sqrt N * (‖cN‖ * commK S * (S.L : ℝ) ^ 2 * γ * WalkLocal.vectorBlockSpacing S y.1 ^ (-2 : ℤ) * M) :=
          mul_le_mul_of_nonneg_left (by rw [NopL_apply]; exact hN) (Real.sqrt_nonneg _)
      _ = _ := by ring
  · refine ContinuousLinearMap.ext fun f => ?_
    rw [NpL_apply, NpL_apply]
    refine Prod.ext rfl (Prod.ext (funext fun x => ?_) rfl)
    change piL hG S (fun x => cN • brk (Φ.ψ x) (hhL hD q.1 f x)) x =
      piL hG S (fun x => cN • brk (Φ₂.ψ x) (hhL hD q.1 f x)) x
    rw [piL_apply, piL_apply]
    congr 1
    show cN • brk (Φ.ψ x) (hhL hD q.1 f x) = cN • brk (Φ₂.ψ x) (hhL hD q.1 f x)
    rcases near_or_far hD q.1 x with hn | hf
    · rw [(agree_of_eqOn hEq hn).2.2.1 x (dinf_self_le' x 4)]
    · rw [show hhL hD q.1 f x = 0 from hh_zero hD q.1 f (hf x (dinf_self_le' x 4))]
      simp [brk]
  · refine WalkLocal.triple_linear_family_analyticAt fun f => ?_
    obtain ⟨-, hψ, -⟩ := move_data_analytic v
    show AnalyticAt ℂ (fun v₂ : Form1 N (SequenceAverages.N0 S) × Form2 N (SequenceAverages.N0 S) ×
        Form0 N (SequenceAverages.N0 S) × Form1 N (SequenceAverages.N0 S) =>
      ((0 : Form2 N (SequenceAverages.N0 S)),
        (fun x => RelativeAverage.piL hG (cN • brk (v₂.2.2.1 x) (hhL hD q.1 f x))),
        (0 : Form1 N (SequenceAverages.N0 S)))) v
    exact analyticAt_const.prod ((analyticAt_pi_iff.2 fun x =>
      ((RelativeAverage.piL hG).analyticAt _).comp
        ((CoreLean.SFAnalytic.brk_analyticAt (hψ x) analyticAt_const).const_smul (c := cN))).prod analyticAt_const)
  · rw [NpL_apply, NpL_apply]
    refine Prod.ext (funext fun μ => funext fun ν => funext fun x =>
        show (0 : Mat) = Ad (u x) 0 by simp [Ad])
      (Prod.ext (funext fun x => ?_) (funext fun μ => funext fun x => show (0 : Mat) = Ad (u x) 0 by simp [Ad]))
    show piL hG S (fun x => cN • brk (Ad (u x) (Φ.ψ x)) (hhL hD q.1 ((fieldKind β).act u f) x)) x =
      Ad (u x) (piL hG S (fun x => cN • brk (Φ.ψ x) (hhL hD q.1 f x)) x)
    rw [piL_apply, piL_apply, hhF_gauge, ← proj_Ad hG (hu x), Ad_smul, CoreLean.Ad_brk]
    rfl

end Np

end WalkFamilies
end CoreLean

end
