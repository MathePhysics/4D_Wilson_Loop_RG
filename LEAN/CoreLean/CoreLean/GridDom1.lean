module

public import CoreLean.LGStmt
public import CoreLean.RealWalkFamiliesII
public import CoreLean.GridU17
public import CoreLean.GridParam

@[expose] public section

/-! # The local domains are carried by correspondences of sites

Each local domain `𝔔(□, r)` of the families of `lem:walk-locality` is defined by the bounds `eq:cube-setting` of a
representation of the configuration on `□̃^{r+9}` (`QSmall`, through `smallCfg`), and for `r = 0` by bounds of the norms
and of the Hölder moduli of `K`, `ψ`, `p` on `□̃⁹` (`QvT`, through `vxSize`). A correspondence of a set `Q'` of sites
of one setting with a set `Q` of another (`SiteCorr`: a map `ψ` of `Q'` into `Q` which carries the unit steps and the
differences of the coordinates) pulls back representations, gauge transformations, forms, norms, and Hölder quotients
along the shortest paths; so a quadruple which agrees on `Q'` with the pull-back of a quadruple of `𝔔(□, r)` lies in
`𝔔'(□', r)` (proof of `lem:walk-locality`, "Lastly, each of the sets"). The grid map gives such correspondences in
both directions (`GridDom2`).
* `SiteCorr`, `Quad.comap`, `smallCfg_corr`, `QSmall_corr`, `supIn_corr_le`, `holdIn_corr_le`, `vxSize_corr_le`,
  `QvT_corr`; the families `Qw_corr`, `Qu_corr`, `QY_corr`, `QXT_corr`, `QGam_corr`, `QGam'_corr`, `QGamXT_corr`. -/

open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean
namespace GridMaps

open Lattices WalkFamilies WalkBridge PartitionUnity WalkLocal Transports

variable {N : ℕ}

section Corr

variable {S S' : SeqDom}

/-- **A correspondence of a set `Q'` of sites of the second setting with a set `Q` of the first**: a map `ψ` of `Q'`
into `Q` which carries the unit steps in `Q'` and the minimal representatives of the coordinate differences, the direction
`μ` to the direction `σ(μ)`. -/
structure SiteCorr (Q : Set (Site (SequenceAverages.N0 S))) (Q' : Set (Site (SequenceAverages.N0 S'))) where
  σ : Equiv.Perm (Fin 4)
  ψ : Site (SequenceAverages.N0 S') → Site (SequenceAverages.N0 S)
  maps : ∀ y ∈ Q', ψ y ∈ Q
  unit_step : ∀ μ y, y ∈ Q' → y + CoreLean.unit _ μ ∈ Q' → ψ (y + CoreLean.unit _ μ) = ψ y + CoreLean.unit _ (σ μ)
  vma : ∀ y y', y ∈ Q' → y' ∈ Q' → ∀ μ, (ψ y' (σ μ) - ψ y (σ μ)).valMinAbs = (y' μ - y μ).valMinAbs

/-- **The pull-back of a quadruple** along a map of the sites and a permutation of the directions. -/
def _root_.CoreLean.WalkFamilies.Quad.comap (Φ : Quad S N) (σ : Equiv.Perm (Fin 4)) (ψ : Site (SequenceAverages.N0 S') → Site (SequenceAverages.N0 S)) : Quad S' N :=
  ⟨fun μ y => Φ.U (σ μ) (ψ y), fun μ ν y => Φ.K (σ μ) (σ ν) (ψ y), fun y => Φ.ψ (ψ y), fun μ y => Φ.p (σ μ) (ψ y)⟩

variable {Q : Set (Site (SequenceAverages.N0 S))} {Q' : Set (Site (SequenceAverages.N0 S'))}

namespace SiteCorr

variable (C : SiteCorr Q Q')

lemma step_mem {μ : Fin 4} {y : Site (SequenceAverages.N0 S')} (hy : y ∈ Q') (hye : y + CoreLean.unit _ μ ∈ Q') :
    C.ψ y + CoreLean.unit _ (C.σ μ) ∈ Q := by
  rw [← C.unit_step μ y hy hye]; exact C.maps _ hye

lemma injOn : Set.InjOn C.ψ Q' := by
  intro y hy y' hy' h
  funext μ
  have h1 := C.vma y y' hy hy' μ
  rw [h, sub_self, ZMod.valMinAbs_zero] at h1
  have h2 : y' μ - y μ = 0 := by
    rw [← ZMod.coe_valMinAbs (y' μ - y μ), ← h1]; push_cast; rfl
  exact (sub_eq_zero.1 h2).symm

lemma step_back {μ : Fin 4} {y : Site (SequenceAverages.N0 S')} (hy : y - CoreLean.unit _ μ ∈ Q') (hye : y ∈ Q') :
    C.ψ (y - CoreLean.unit _ μ) = C.ψ y - CoreLean.unit _ (C.σ μ) := by
  have h := C.unit_step μ (y - CoreLean.unit _ μ) hy (by rw [sub_add_cancel]; exact hye)
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

lemma d1_eq {y y' : Site (SequenceAverages.N0 S')} (hy : y ∈ Q') (hy' : y' ∈ Q') :
    Blocks.d1 (C.ψ y) (C.ψ y') = Blocks.d1 y y' := by
  unfold Blocks.d1 Blocks.cd
  refine (Equiv.sum_comp C.σ _).symm.trans (Finset.sum_congr rfl fun ν _ => ?_)
  rw [C.vma y' y hy' hy ν]

/-- The image of a bond under the correspondence. -/
def bond (b : Bond (SequenceAverages.N0 S')) : Bond (SequenceAverages.N0 S) := ⟨C.ψ b.site, C.σ b.dir, b.pos⟩

lemma bond_plus {b : Bond (SequenceAverages.N0 S')} (h1 : b.site ∈ Q') (h2 : b.plus ∈ Q') :
    (C.bond b).plus = C.ψ b.plus := by
  rcases b with ⟨x, μ, s⟩
  cases s
  · simp only [Bond.plus, bond, Bool.false_eq_true, ite_false] at h2 ⊢
    exact (C.step_back h2 h1).symm
  · simp only [Bond.plus, bond, ite_true] at h2 ⊢
    exact (C.unit_step μ x h1 h2).symm

lemma isPath_map {s : Site (SequenceAverages.N0 S')} {γ : List (Bond (SequenceAverages.N0 S'))}
    (hγ : ∀ b ∈ γ, b.site ∈ Q' ∧ b.plus ∈ Q') (h : IsPath s γ) :
    IsPath (C.ψ s) (γ.map C.bond) ∧ pend (C.ψ s) (γ.map C.bond) = C.ψ (pend s γ) := by
  induction γ generalizing s with
  | nil => exact ⟨trivial, rfl⟩
  | cons b γ ih =>
    obtain ⟨hb, hγ'⟩ := h
    have hbm := hγ b (List.mem_cons_self ..)
    have hp := C.bond_plus hbm.1 hbm.2
    obtain ⟨ih1, ih2⟩ := ih (fun b' hb' => hγ b' (List.mem_cons_of_mem _ hb')) hγ'
    refine ⟨⟨by simp only [bond, hb], ?_⟩, ?_⟩
    · rw [hp]; exact ih1
    · show pend (C.bond b).plus (γ.map C.bond) = C.ψ (pend b.plus γ)
      rw [hp]; exact ih2

end SiteCorr

/-- `sSup s ≤ sSup t` for sets of reals each of whose elements is bounded by an element of `t`, `t` bounded above
with nonnegative elements. -/
lemma sSup_le_of_dom {s t : Set ℝ} (ht : BddAbove t) (ht0 : ∀ y ∈ t, 0 ≤ y) (h : ∀ x ∈ s, ∃ y ∈ t, x ≤ y) :
    sSup s ≤ sSup t := by
  rcases s.eq_empty_or_nonempty with hs | hs
  · rw [hs, Real.sSup_empty]; exact Real.sSup_nonneg ht0
  · refine csSup_le hs fun x hx => ?_
    obtain ⟨y, hy, hxy⟩ := h x hx
    exact hxy.trans (le_csSup ht hy)

variable (C : SiteCorr Q Q')

/-- **Representations are pulled back along a correspondence**: if `𝐔'` agrees on the bonds of `Q'` with the pull-back
of `𝐔`, and `𝐔` is small on `Q` with the numbers `(α, α₁)` at the scale `j`, then `𝐔'` is small on `Q'` with the same
numbers at the same scale. -/
theorem smallCfg_corr (hL : S'.L = S.L) {GG : GaugeGroup N} {j : ℕ} {U : Config N (SequenceAverages.N0 S)}
    {U' : Config N (SequenceAverages.N0 S')}
    (hU : ∀ μ y, y ∈ Q' → y + CoreLean.unit _ μ ∈ Q' → U' μ y = U (C.σ μ) (C.ψ y)) {α α₁ : ℝ}
    (h : smallCfg GG j Q U α α₁) : smallCfg GG j Q' U' α α₁ := by
  obtain ⟨U0, B, hrel, A, v, hv, hA, hB, hg, hb1, hb2⟩ := h
  refine ⟨fun μ y => U0 (C.σ μ) (C.ψ y), fun μ y => B (C.σ μ) (C.ψ y), fun μ y hy hye => ?_, fun μ y => A (C.σ μ) (C.ψ y),
    fun y => v (C.ψ y), fun y => hv _, fun μ y => hA _ _, fun μ y => hB _ _, fun μ y hy hye => ?_,
    fun μ y hy hye => ?_, fun μ μ' ν y h1 h2 h3 h4 h5 => ?_⟩
  · rw [hU μ y hy hye, hrel (C.σ μ) _ (C.maps y hy) (C.step_mem hy hye)]
    rfl
  · have := hg (C.σ μ) _ (C.maps y hy) (C.step_mem hy hye)
    show v (C.ψ y) * U0 (C.σ μ) (C.ψ y) * (v (C.ψ (y + CoreLean.unit _ μ)))⁻¹ = _
    rw [C.unit_step μ y hy hye]
    exact this
  · rw [hL]; exact hb1 (C.σ μ) _ (C.maps y hy) (C.step_mem hy hye)
  · have e1 : C.ψ (y + CoreLean.unit _ μ') = C.ψ y + CoreLean.unit _ (C.σ μ') := C.unit_step μ' y h1 h4
    have e2 : C.ψ (y + CoreLean.unit _ μ' + CoreLean.unit _ ν) = C.ψ y + CoreLean.unit _ (C.σ μ') + CoreLean.unit _ (C.σ ν) := by
      rw [C.unit_step ν _ h4 h5, e1]
    have := hb2 (C.σ μ) (C.σ μ') (C.σ ν) (C.ψ y) (C.maps y h1) (C.step_mem h1 h2) (C.step_mem h1 h3) (C.step_mem h1 h4)
      (by rw [← e2]; exact C.maps _ h5)
    show (S'.L : ℝ) ^ j * ‖A (C.σ μ) (C.ψ y)‖ + ((S'.L : ℝ) ^ j) ^ 2 * ‖A (C.σ ν) (C.ψ (y + CoreLean.unit _ μ')) - A (C.σ ν) (C.ψ y)‖ ≤ α ∧
      (S'.L : ℝ) ^ j * ‖B (C.σ μ) (C.ψ y)‖ +
        ((S'.L : ℝ) ^ j) ^ 2 * ‖Ad (U0 (C.σ μ') (C.ψ y)) (B (C.σ ν) (C.ψ (y + CoreLean.unit _ μ'))) - B (C.σ ν) (C.ψ y)‖ ≤ α₁
    rw [e1, hL]
    exact this

end Corr

section Cubes

variable {S S' : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {hM' : 12 ≤ S'.L ^ S'.mM}
  {hR' : 12 * S'.L ≤ S'.R}

/-- The configurations of quadruples which agree on `Q'` with a pull-back agree with the pull-back on the bonds. -/
lemma eqOn_U {Q' : Set (Site (SequenceAverages.N0 S'))} {Φ : Quad S N} {Φ' : Quad S' N}
    {σ : Equiv.Perm (Fin 4)} {ψ : Site (SequenceAverages.N0 S') → Site (SequenceAverages.N0 S)}
    (h : Φ'.EqOn (Φ.comap σ ψ) Q') :
    ∀ μ y, y ∈ Q' → y + CoreLean.unit _ μ ∈ Q' → Φ'.U μ y = Φ.U (σ μ) (ψ y) :=
  fun μ y hy hye => (h.2.1 μ y hy hye).1

/-- **Smallness on a cube is carried by a correspondence of the cubes**, the levels and the numbers `L` equal. -/
theorem QSmall_corr (hL : S'.L = S.L) {GG : GaugeGroup N} {c : ℝ} {m : ℕ} {q : Cube S hM hR} {q' : Cube S' hM' hR'}
    (hlev : (q'.1 : ℕ) = q.1) (C : SiteCorr (enl q m) (enl q' m)) {Φ : Quad S N} {Φ' : Quad S' N}
    (h : Φ'.EqOn (Φ.comap C.σ C.ψ) (enl q' m)) (hΦ : Φ ∈ QSmall GG c m q) : Φ' ∈ QSmall GG c m q' := by
  obtain ⟨α, α₁, h0, h1, hc, hs⟩ := hΦ
  refine ⟨α, α₁, h0, h1, hc, ?_⟩
  have := smallCfg_corr C hL (eqOn_U h) hs
  unfold QSmall at *
  rw [hlev]
  exact this

end Cubes

section Holder

variable {S S' : SeqDom} {Q : Set (Site (SequenceAverages.N0 S))} {Q' : Set (Site (SequenceAverages.N0 S'))}
  (C : SiteCorr Q Q')

/-- **The suprema of norms are not increased by a pull-back** along a correspondence. -/
theorem supIn_corr_le {ι : Type*} [Finite ι] (e : ι → ι) (f : ι → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)
    (f' : ι → Site (SequenceAverages.N0 S') → Matrix (Fin N) (Fin N) ℂ) (P : ι → Site (SequenceAverages.N0 S) → Prop)
    (P' : ι → Site (SequenceAverages.N0 S') → Prop) (h : ∀ i y, P' i y → P (e i) (C.ψ y) ∧ f' i y = f (e i) (C.ψ y)) :
    supIn (S := S') f' P' ≤ supIn (S := S) f P := by
  refine sSup_le_of_dom ((supIn_idx_finite (S := S) P).image _).bddAbove ?_ ?_
  · rintro _ ⟨a, -, rfl⟩; exact norm_nonneg _
  · rintro _ ⟨⟨i, y⟩, hy, rfl⟩
    obtain ⟨h1, h2⟩ := h i y hy
    exact ⟨_, ⟨⟨e i, C.ψ y⟩, h1, rfl⟩, le_of_eq (by simp only [h2])⟩

/-- The value of a configuration at the image of a bond of a path in `Q'`. -/
lemma val_bond {U : Config N (SequenceAverages.N0 S)} {U' : Config N (SequenceAverages.N0 S')}
    (hU : ∀ μ y, y ∈ Q' → y + CoreLean.unit _ μ ∈ Q' → U' μ y = U (C.σ μ) (C.ψ y)) {b : Bond (SequenceAverages.N0 S')}
    (h1 : b.site ∈ Q') (h2 : b.plus ∈ Q') : U.val (C.bond b) = U'.val b := by
  rcases b with ⟨x, μ, s⟩
  cases s
  · simp only [Bond.plus, Bool.false_eq_true, ite_false] at h2
    simp only [Config.val, SiteCorr.bond, Bool.false_eq_true, ite_false]
    rw [← C.step_back h2 h1, hU μ _ h2 (by rw [sub_add_cancel]; exact h1)]
  · simp only [Bond.plus, ite_true] at h2
    simp only [Config.val, SiteCorr.bond, ite_true]
    rw [hU μ x h1 h2]

/-- **The Hölder numbers along the shortest paths are not increased by a pull-back** along a correspondence of the
sets which contain the paths, the numbers `L` equal. -/
theorem holdIn_corr_le (hL : S'.L = S.L) {ι : Type*} [Finite ι] (e : ι → ι) (j : ℕ) {U : Config N (SequenceAverages.N0 S)}
    {U' : Config N (SequenceAverages.N0 S')}
    (hU : ∀ μ y, y ∈ Q' → y + CoreLean.unit _ μ ∈ Q' → U' μ y = U (C.σ μ) (C.ψ y)) (β : ℝ)
    (f : ι → Site (SequenceAverages.N0 S) → Matrix (Fin N) (Fin N) ℂ)
    (f' : ι → Site (SequenceAverages.N0 S') → Matrix (Fin N) (Fin N) ℂ) (P : ι → Site (SequenceAverages.N0 S) → Prop)
    (P' : ι → Site (SequenceAverages.N0 S') → Prop)
    (h : ∀ i y, P' i y → y ∈ Q' ∧ P (e i) (C.ψ y) ∧ f' i y = f (e i) (C.ψ y)) :
    holdIn (S := S') j U' β f' P' Q' ≤ holdIn (S := S) j U β f P Q := by
  refine sSup_le_of_dom ((holdIdx_finite (S := S) j P Q).image _).bddAbove ?_ ?_
  · rintro _ ⟨a, -, rfl⟩
    exact mul_nonneg (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)) _)
      (norm_nonneg _)
  · rintro _ ⟨⟨i, y, y', γ⟩, ⟨hP1, hP2, hne, hd, hγ, hpath⟩, rfl⟩
    obtain ⟨hyQ, hPy, hfy⟩ := h i y hP1
    obtain ⟨hyQ', hPy', hfy'⟩ := h i y' hP2
    obtain ⟨hpm, hpe⟩ := C.isPath_map hpath hγ.1
    have hd1 := C.d1_eq hyQ hyQ'
    have hhol : U.hol (γ.map C.bond) = U'.hol γ := by
      unfold Config.hol
      rw [List.map_map]
      congr 1
      refine List.map_congr_left fun b hb => ?_
      exact val_bond C hU (hpath b hb).1 (hpath b hb).2
    refine ⟨_, ⟨⟨e i, C.ψ y, C.ψ y', γ.map C.bond⟩, ⟨hPy, hPy', fun he => hne (C.injOn hyQ hyQ' he), ?_, ⟨hpm, ?_, ?_⟩,
      ?_⟩, rfl⟩, le_of_eq ?_⟩
    · rw [hd1, ← hL]; exact hd
    · rw [hpe, hγ.2.1]
    · rw [List.length_map, hγ.2.2, hd1]
    · intro b hb
      obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.1 hb
      refine ⟨C.maps _ (hpath b₀ hb₀).1, ?_⟩
      rw [C.bond_plus (hpath b₀ hb₀).1 (hpath b₀ hb₀).2]
      exact C.maps _ (hpath b₀ hb₀).2
    · unfold holdTerm
      simp only
      rw [hd1, hhol, ← hfy, ← hfy', hL]

end Holder

section Families

variable {S S' : SeqDom} {hM : 12 ≤ S.L ^ S.mM} {hR : 12 * S.L ≤ S.R} {hM' : 12 ≤ S'.L ^ S'.mM}
  {hR' : 12 * S'.L ≤ S'.R}

/-- **The sizes `vxSize` of the second entry are not increased by a pull-back** along a correspondence of `□̃⁹` with
`□'̃⁹`, the levels and the numbers `L`, `k` equal. -/
theorem vxSize_corr_le (hL : S'.L = S.L) (hk : S'.k = S.k) {q : Cube S hM hR} {q' : Cube S' hM' hR'}
    (hlev : (q'.1 : ℕ) = q.1) (C : SiteCorr (enl q 9) (enl q' 9)) (β : ℝ) {Φ : Quad S N} {Φ' : Quad S' N}
    (h : Φ'.EqOn (Φ.comap C.σ C.ψ) (enl q' 9)) : vxSize q' β Φ' ≤ vxSize q β Φ := by
  have hU := eqOn_U h
  have hsp : sp S'.L S'.k q'.1 = sp S.L S.k q.1 := by rw [hL, hk, hlev]
  have hspn : 0 ≤ sp S.L S.k q.1 := (Lattices.sp_pos (k := S.k) S.Lpos _).le
  have hplaq : ∀ (i : Fin 4 × Fin 4) y, plaqIn (enl q' 9) i y →
      plaqIn (enl q 9) (Prod.map C.σ C.σ i) (C.ψ y) ∧
        Φ'.K i.1 i.2 y = Φ.K (Prod.map C.σ C.σ i).1 (Prod.map C.σ C.σ i).2 (C.ψ y) := by
    rintro i y ⟨h1, h2, h3, h4⟩
    have e1 : C.ψ (y + CoreLean.unit _ i.1) = C.ψ y + CoreLean.unit _ (C.σ i.1) := C.unit_step _ y h1 h2
    refine ⟨⟨C.maps y h1, C.step_mem h1 h2, C.step_mem h1 h3, ?_⟩, h.2.2 i.1 i.2 y h1 h2 h3 h4⟩
    show C.ψ y + CoreLean.unit _ (C.σ i.1) + CoreLean.unit _ (C.σ i.2) ∈ enl q 9
    rw [← e1, ← C.unit_step _ _ h2 h4]; exact C.maps _ h4
  have hsite : ∀ (i : Unit) y, siteIn (enl q' 9) i y → siteIn (enl q 9) i (C.ψ y) ∧ Φ'.ψ y = Φ.ψ (C.ψ y) :=
    fun _ y hy => ⟨C.maps y hy, h.1 y hy⟩
  have hbond : ∀ (μ : Fin 4) y, bondIn (enl q' 9) μ y → bondIn (enl q 9) (C.σ μ) (C.ψ y) ∧ Φ'.p μ y = Φ.p (C.σ μ) (C.ψ y) :=
    fun μ y hy => ⟨⟨C.maps y hy.1, C.step_mem hy.1 hy.2⟩, (h.2.1 μ y hy.1 hy.2).2⟩
  unfold vxSize
  rw [hsp, hlev]
  refine add_le_add (add_le_add (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (pow_nonneg hspn _))
    (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (pow_nonneg hspn _))) (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hspn _))
  · exact supIn_corr_le C (Prod.map C.σ C.σ) _ _ _ _ hplaq
  · exact holdIn_corr_le C hL (Prod.map C.σ C.σ) _ hU β _ _ _ _ fun i y hy => ⟨hy.1, hplaq i y hy⟩
  · exact supIn_corr_le C id _ _ _ _ hsite
  · exact holdIn_corr_le C hL id _ hU β _ _ _ _ fun i y hy => ⟨hy, hsite i y hy⟩
  · exact supIn_corr_le C C.σ _ _ _ _ hbond

/-- **A correspondence of the local domains**: a quadruple which agrees on `□'̃^{r+9}` with the pull-back of a quadruple
of `𝔔(□, r)` along a correspondence of `□̃^{r+9}` with `□'̃^{r+9}` lies in `𝔔'(□', r)`, the levels equal. -/
def DomCorr (𝔔 : DomFamily (S := S) (hM := hM) (hR := hR) (N := N))
    (𝔔' : DomFamily (S := S') (hM := hM') (hR := hR') (N := N)) : Prop :=
  ∀ (q : Cube S hM hR) (q' : Cube S' hM' hR') (r : ℕ), (q'.1 : ℕ) = q.1 →
    ∀ (C : SiteCorr (enl q (r + 9)) (enl q' (r + 9))) (Φ : Quad S N) (Φ' : Quad S' N),
      Φ'.EqOn (Φ.comap C.σ C.ψ) (enl q' (r + 9)) → Φ ∈ 𝔔 q r → Φ' ∈ 𝔔' q' r

lemma DomCorr.inter {𝔔₁ 𝔔₂ : DomFamily (S := S) (hM := hM) (hR := hR) (N := N)}
    {𝔔₁' 𝔔₂' : DomFamily (S := S') (hM := hM') (hR := hR') (N := N)} (h₁ : DomCorr 𝔔₁ 𝔔₁') (h₂ : DomCorr 𝔔₂ 𝔔₂') :
    DomCorr (fun q r => 𝔔₁ q r ∩ 𝔔₂ q r) (fun q r => 𝔔₁' q r ∩ 𝔔₂' q r) :=
  fun q q' r hlev C Φ Φ' h hΦ => ⟨h₁ q q' r hlev C Φ Φ' h hΦ.1, h₂ q q' r hlev C Φ Φ' h hΦ.2⟩

variable (hL : S'.L = S.L) (hk : S'.k = S.k) (GG : GaugeGroup N)

include hL in
theorem Qw_corr (c : ℝ) : DomCorr (Qw (hM := hM) (hR := hR) GG c) (Qw (hM := hM') (hR := hR') GG c) := by
  intro q q' r hlev C Φ Φ' h hΦ
  unfold Qw at *
  by_cases hr : r = 0
  · subst hr
    rw [if_pos rfl] at hΦ ⊢
    exact QSmall_corr hL hlev C h hΦ
  · rw [if_neg hr]; exact Set.mem_univ _

include hL in
theorem Qu_corr (c : ℝ) : DomCorr (Qu (hM := hM) (hR := hR) GG c) (Qu (hM := hM') (hR := hR') GG c) := by
  intro q q' r hlev C Φ Φ' h hΦ
  unfold Qu at *
  by_cases hr : r = 0
  · subst hr
    rw [if_pos rfl] at hΦ ⊢
    exact QSmall_corr hL hlev C h hΦ
  · rw [if_neg hr]; exact Set.mem_univ _

include hL in
theorem QY_corr (c cE : ℝ) (RX : ℕ) :
    DomCorr (QY (hM := hM) (hR := hR) GG c cE RX) (QY (hM := hM') (hR := hR') GG c cE RX) := by
  intro q q' r hlev C Φ Φ' h hΦ
  unfold QY at *
  by_cases hr : r = 0
  · subst hr
    rw [if_pos rfl] at hΦ ⊢
    exact ⟨QSmall_corr hL hlev C h hΦ.1, QSmall_corr hL hlev C h hΦ.2⟩
  · rw [if_neg hr] at hΦ ⊢
    by_cases hX : r = RX
    · subst hX
      rw [if_pos rfl] at hΦ ⊢
      exact QSmall_corr hL hlev C h hΦ
    · rw [if_neg hX]; exact Set.mem_univ _

include hL hk in
theorem QvT_corr (c γ β : ℝ) :
    DomCorr (QvT (hM := hM) (hR := hR) GG c γ β) (QvT (hM := hM') (hR := hR') GG c γ β) := by
  intro q q' r hlev C Φ Φ' h hΦ
  unfold QvT at *
  by_cases hr : r = 0
  · subst hr
    rw [if_pos rfl] at hΦ ⊢
    exact ⟨QSmall_corr hL hlev C h hΦ.1, (vxSize_corr_le hL hk hlev C β h).trans_lt hΦ.2⟩
  · rw [if_neg hr]; exact Set.mem_univ _

include hL hk in
theorem QXT_corr (c cE : ℝ) (RX : ℕ) (γ β : ℝ) :
    DomCorr (QXT (hM := hM) (hR := hR) GG c cE RX γ β) (QXT (hM := hM') (hR := hR') GG c cE RX γ β) :=
  DomCorr.inter (QY_corr hL GG c cE RX) (QvT_corr hL hk GG c γ β)

include hL in
theorem QGam_corr (c cE : ℝ) (RX : ℕ) (cGam : ℝ) :
    DomCorr (QGam (hM := hM) (hR := hR) GG c cE RX cGam) (QGam (hM := hM') (hR := hR') GG c cE RX cGam) := by
  intro q q' r hlev C Φ Φ' h hΦ
  unfold QGam at *
  by_cases hr : r = 0
  · subst hr
    rw [if_pos rfl] at hΦ ⊢
    exact ⟨QY_corr hL GG c cE RX q q' 0 hlev C Φ Φ' h hΦ.1, QSmall_corr hL hlev C h hΦ.2⟩
  · rw [if_neg hr] at hΦ ⊢
    exact QY_corr hL GG c cE RX q q' r hlev C Φ Φ' h hΦ

include hL in
theorem QGam'_corr (c cE : ℝ) (RX : ℕ) (cGam : ℝ) (RW n : ℕ) (cGam' : ℝ) :
    DomCorr (QGam' (hM := hM) (hR := hR) GG c cE RX cGam RW n cGam')
      (QGam' (hM := hM') (hR := hR') GG c cE RX cGam RW n cGam') := by
  intro q q' r hlev C Φ Φ' h hΦ
  unfold QGam' at *
  by_cases hc : r = RW ∧ (q.1 : ℕ) = n
  · have hc' : r = RW ∧ (q'.1 : ℕ) = n := ⟨hc.1, hlev.trans hc.2⟩
    rw [if_pos hc] at hΦ
    rw [if_pos hc']
    obtain ⟨rfl, -⟩ := hc
    exact QSmall_corr hL hlev C h hΦ
  · have hc' : ¬ (r = RW ∧ (q'.1 : ℕ) = n) := fun h' => hc ⟨h'.1, hlev.symm.trans h'.2⟩
    rw [if_neg hc] at hΦ
    rw [if_neg hc']
    exact QGam_corr hL GG c cE RX cGam q q' r hlev C Φ Φ' h hΦ

include hL hk in
theorem QGamXT_corr (c cE : ℝ) (RX : ℕ) (cGam : ℝ) (RW n : ℕ) (cGam' γ β : ℝ) :
    DomCorr (QGamXT (hM := hM) (hR := hR) GG c cE RX cGam RW n cGam' γ β)
      (QGamXT (hM := hM') (hR := hR') GG c cE RX cGam RW n cGam' γ β) :=
  DomCorr.inter (QGam'_corr hL GG c cE RX cGam RW n cGam') (QvT_corr hL hk GG c γ β)

end Families

end GridMaps
end CoreLean
