module

public import CoreLean.WilsonLoop.Core.PlainStepDecay
public import CoreLean.WilsonLoop.Core.PlainStepPatch

/-!
# One link of the recursion for a chain and its plain chain

Core, `lem:chain-far`, "The differences of the data" and "The recursion": if the two configurations before a link differ by a move which decays from the treated components, and the field of the chain decays from them as well, then the configurations of the link differ by a move which decays with half the rate.

## Main definitions

* `DomainSeq.IsDecayingMove`, `DomainSeq.IsDecayingForm`: a move and a form which decay in the weighted distance from a set.

## Main statements

* `DomainSeq.cell_subset_of_mem`: the blocks at the ends of an outer bond.
* `exists_plainStep_next`: **one link of the recursion**.
-/

@[expose] public section

open Finset
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace CoreLean.WilsonLoop

open AverageHolo RetainedVariational SequenceIndex

variable {N : ℕ} [NeZero N] {G : GaugeGroup N}

/-- **A move which decays from a set** (Core, `eq:chain-far-configuration`, `eq:chain-far-configuration-bound`): on `E` the configuration `U` is the move of `V` by `F` and `w`, whose size at `x`, in the unit of the sequence `D`, is at most `A e^{-γr}` for every lower bound `r` of the weighted distance of `x` from `T`, for the distance of the sequence `D₀`. -/
def DomainSeq.IsDecayingMove (G : GaugeGroup N) {S : Scales} {e e₀ R R₀ : ℕ} {he : e ≤ S.mT} {he₀ : e₀ ≤ S.mT} [NeZero R₀] (D : DomainSeq S e he R) (D₀ : DomainSeq S e₀ he₀ R₀) (E T : Finset (Site S.size)) (A γ : ℝ) (V : Config N S.size) (F : Form1 N S.size) (w : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ) (U : Config N S.size) : Prop :=
  ∃ p : Site S.size → ℝ, D.IsLayerMove G E V p F w U ∧ ∀ x ∈ E, ∀ r : ℝ, (∀ v ∈ T, r ≤ D₀.siteDist x v) → p x ≤ A * Real.exp (-(γ * r))

/-- **A form which decays from a set** (Core, `lem:chain-far`, "The recursion", the bound of `N(𝐇_i; z)`), with values in `𝔤^c`, in the units of the sequence `D`. -/
def DomainSeq.IsDecayingForm (G : GaugeGroup N) {S : Scales} {e e₀ R R₀ : ℕ} {he : e ≤ S.mT} {he₀ : e₀ ≤ S.mT} [NeZero R₀] (D : DomainSeq S e he R) (D₀ : DomainSeq S e₀ he₀ R₀) (E T : Finset (Site S.size)) (A γ : ℝ) (H : Form1 N S.size) : Prop :=
  ∀ b ∈ bondsIn E, H b.1 b.2 ∈ G.lieC ∧ ∀ r : ℝ, (∀ v ∈ T, r ≤ D₀.siteDist b.2 v) → D.spacingAt b.2 * ‖H b.1 b.2‖ ≤ A * Real.exp (-(γ * r))

omit [NeZero N] in
/-- **The blocks at the ends of an outer bond** (Core, `lem:chain-far`, "The differences of the data"): let a site `x` of `W` lie in every domain of `D''` of which it lies in the domain of `D`, and let `W` contain `Ω₁''`. Then the block of `D` at `x` lies in `W`, and its sites have the same property. -/
theorem DomainSeq.cell_subset_of_mem {S : Scales} {e e' R R' : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} (D : DomainSeq S e he R) (D'' : DomainSeq S e' he' R') {W : Finset (Site S.size)} (hW : D''.Ω 1 ⊆ W) {x : Site S.size} (hx : x ∈ W) (h : ∀ j, x ∈ D.Ω j → x ∈ D''.Ω j) :
    ∀ y ∈ (S.cells (D.toDomSeq.sc x) (D.toDomSeq.sc_le x)).sites ((S.cells (D.toDomSeq.sc x) (D.toDomSeq.sc_le x)).cubeOf x), y ∈ W ∧ ∀ j, y ∈ D.Ω j → y ∈ D''.Ω j := by
  obtain ⟨j, hj⟩ : ∃ j : ℕ, j = D.toDomSeq.sc x := ⟨_, rfl⟩
  have hjk : j ≤ S.k := hj ▸ D.toDomSeq.sc_le x
  have hxj : x ∈ D.Ω j := hj ▸ D.toDomSeq.mem_sc x
  have hxj' : x ∈ D''.Ω j := h j hxj
  have hcell : (S.cells j hjk).sites ((S.cells j hjk).cubeOf x) ⊆ D''.Ω j := D''.isUnion_cells hjk x hxj'
  intro y hy
  have hy' : y ∈ (S.cells j hjk).sites ((S.cells j hjk).cubeOf x) := by
    subst hj
    exact hy
  have hyj : y ∈ D''.Ω j := hcell hy'
  refine ⟨?_, fun i hi ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos j with h₀ | h₀
    · subst h₀
      have hc : (S.cells 0 hjk).cubeOf y = (S.cells 0 hjk).cubeOf x := CubeGrid.mem_sites.1 hy'
      have hone (z : Site S.size) : z = (S.cells 0 hjk).centre ((S.cells 0 hjk).cubeOf z) := by
        have h₁ : Blocks.dinf z ((S.cells 0 hjk).centre ((S.cells 0 hjk).cubeOf z)) ≤ ((S.cells 0 hjk).side - 1) / 2 :=
          mem_siteBox.1 (CubeGrid.sites_subset_siteBox _ (CubeGrid.mem_sites_cubeOf z))
        have h₂ : (S.cells 0 hjk).side = 1 := pow_zero S.L
        rw [h₂] at h₁
        exact Blocks.dinf_eq_zero.1 (Nat.le_zero.1 h₁)
      rw [hone y, hc, ← hone x]
      exact hx
    · exact hW (D''.Ω_anti h₀ hyj)
  · rcases Nat.lt_or_ge j i with hji | hji
    swap
    · exact D''.Ω_anti hji hyj
    exfalso
    have hy₁ : y ∈ D.Ω (j + 1) := D.Ω_anti hji hi
    have hjk₁ : j + 1 ≤ S.k := ((D.toDomSeq.mem_iff y (j + 1)).1 hy₁).trans (D.toDomSeq.sc_le y)
    have hun : (S.cells j hjk).IsUnion (D.Ω (j + 1)) := (D.isUnion (j + 1) hjk₁).of_dvd (Scales.grid_side_dvd _ _ (by omega))
    have hx₁ : x ∈ D.Ω (j + 1) := hun y hy₁ (CubeGrid.mem_sites.2 (CubeGrid.mem_sites.1 hy').symm)
    have h₁ : j + 1 ≤ D.toDomSeq.sc x := (D.toDomSeq.mem_iff x (j + 1)).1 hx₁
    omega

/-- **One link of the recursion** (Core, `lem:chain-far`, "The differences of the data" and "The recursion"): let `M₁` and `M₂` be the values of the minimiser function of a link at the data `V₁` and `V₂` in one chart. Before the link let `P` and `U` be moves of a gauge field `B` with small plaquettes, in the units of the preceding sequence `D''`, and on `E` let `U` be a move of `P` which decays from `T`. Let the field `H` of the link decay from `T` on `E`. At a bond with its first end outside of `T` let the data be equal, or let it be an outer bond with its blocks in `E`, and the data the averages of `P` and of the gauged move of `U` by `H`. Then `M₂` is a move of `M₁` which decays from `T` with half the rate. -/
theorem exists_plainStep_next [CompactSpace G.carrier] (hG : G.LieInput) (L : ℕ) {δ C C' : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C) (hC' : 0 ≤ C') :
    ∃ c ϱ K : ℝ, 0 < c ∧ 1 ≤ K ∧ ∀ {S : Scales}, S.L = L → 11 ≤ S.L → 2 ≤ S.mT → ∀ {e e' e'' e₀ R R' R'' R₀ : ℕ} {he : e ≤ S.mT} {he' : e' ≤ S.mT} {he'' : e'' ≤ S.mT} {he₀ : e₀ ≤ S.mT} [NeZero R] [NeZero R'] [NeZero R''] [NeZero R₀] (D : DomainSeq S e he R) (D' : DomainSeq S e' he' R') (D'' : DomainSeq S e'' he'' R'') (D₀ : DomainSeq S e₀ he₀ R₀),
      2 * S.L ≤ R * S.L ^ e → (2 * S.L + 1) * S.L ≤ R₀ * S.L ^ e₀ → S.L ≤ R' * S.L ^ e' → ϱ ≤ ((R' * S.L ^ e' : ℕ) : ℝ) → (∀ i, D.Ω i ⊆ D₀.Ω i) → (∀ i, D'.Ω i ⊆ D₀.Ω i) →
      ∀ {W E T : Finset (Site S.size)} {Z : MinimiserCentre G S} {V₀ B : GField G S.size} {s u A γ : ℝ} {F : (LBond D'.toSeqDom → Matrix (Fin N) (Fin N) ℂ) → Form1 N S.size} {w : (LBond D'.toSeqDom → Matrix (Fin N) (Fin N) ℂ) → Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ},
      IsComparisonMap D' W V₀ δ C C' s (fun b ↦ D'.complexAxialMinimiser hG W Z.data Z.field Z.radius Z.bound (retainedBackgroundMovedData (Z.data.toLayer D') b)) F w →
      0 ≤ s → s ≤ c → 0 ≤ u → u ≤ c → 0 ≤ A → A ≤ c → 0 ≤ γ → γ ≤ δ → γ ≤ 1 →
      ∀ {V₁ V₂ : ComplexData N S} {M₁ M₂ P U : Config N S.size} {H A₁ A₂ F' : Form1 N S.size} {k₁ k₂ w' : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ}, D'.IsPlainEvaluation hG W Z s V₁ M₁ → D'.IsPlainEvaluation hG W Z s V₂ M₂ →
      D''.PlaqDevLE E u B → D''.IsLayerMove G E B.toConfig (fun _ ↦ u) A₁ k₁ P → D''.IsLayerMove G E B.toConfig (fun _ ↦ u) A₂ k₂ U → D''.IsDecayingMove G D₀ E T A γ P F' w' U → D.IsDecayingForm G D₀ E T A γ H → (∀ j, E ∩ D.Ω j ⊆ D''.Ω j) →
      (∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi ∩ S.bondsWithin i hi W, (S.cells i hi).centre b.2 ∉ T → V₂ i b.1 b.2 = V₁ i b.1 b.2 ∨
        b ∉ D.layerBonds i hi ∧ b ∈ S.bondsMeeting i hi (D.Ω i) ∧ S.bondCells hi b ⊆ E ∧ (∀ x, x = (S.cells i hi).centre b.2 ∨ x = (S.cells i hi).centre (b.2 + unit _ b.1) → (S.cells (D.toDomSeq.sc x) (D.toDomSeq.sc_le x)).sites ((S.cells (D.toDomSeq.sc x) (D.toDomSeq.sc_le x)).cubeOf x) ⊆ E) ∧
          V₁ i b.1 b.2 = S.complexAverage i hi P b.1 b.2 ∧ V₂ i b.1 b.2 = S.complexAverage i hi (D.gaugedMove H U) b.1 b.2) →
      ∃ (H' : Form1 N S.size) (ω : Site S.size → (Matrix (Fin N) (Fin N) ℂ)ˣ), D'.IsDecayingMove G D₀ W T (K * (s + A)) (γ / 2) M₁ H' ω M₂ := by
  obtain ⟨ρ₁, ρ₂, K₀, hρ₁, hρ₂, hK₀, hstep⟩ := exists_plainStep_decay (N := N) hG L
  obtain ⟨c', K', hc', hK', hpatch⟩ := DomainSeq.exists_plainStep_patch (N := N) hG L hρ₁ hρ₂
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℝ, M₀ = (1 + C') * (C * (8 * summationC1 L (1 / 2) (δ / 2))) := ⟨_, rfl⟩
  have hc₁ : 0 ≤ summationC1 L (1 / 2) (δ / 2) := summationC1_nonneg L (1 / 2) (δ / 2)
  have hM₀₀ : 0 ≤ M₀ := by rw [hM₀]; positivity
  have hK'₀ : 0 ≤ K' := zero_le_one.trans hK'
  have hKK : 0 ≤ 2 + K₀ * K' := by positivity
  refine ⟨min (min c' (1 / 8)) (min (1 / (256 * (M₀ + 1))) (c' / ((L : ℝ) ^ 2 + 1))), summationR1 L (1 / 2) (δ / 2), 20 * M₀ * (2 + K₀ * K') * Real.exp 1 + 1, by positivity, le_add_of_nonneg_left (by positivity), ?_⟩
  intro S hS h11 hmT e e' e'' e₀ R R' R'' R₀ he he' he'' he₀ _ _ _ _ D D' D'' D₀ hRM hRM₀ hRM' hϱ hD hD' W E T Z V₀ B s u A γ F w hmap hs hsc hu huc hA hAc hγ hγδ hγ₁ V₁ V₂ M₁ M₂ P U H A₁ A₂ F' k₁ k₂ w' he₁ he₂ hB hP hU hPU hH hΩ hdat
  subst hS
  simp only [le_min_iff] at hsc huc hAc
  obtain ⟨⟨-, hs₈⟩, hsM, -⟩ := hsc
  obtain ⟨⟨-, hu₈⟩, -, huL⟩ := huc
  obtain ⟨⟨hAc', -⟩, -⟩ := hAc
  have hL₁ : (1 : ℝ) ≤ S.L := Nat.one_le_cast.2 S.L_pos
  have hL₂ : 0 < (S.L : ℝ) ^ 2 := by positivity
  have hLL : (S.L : ℝ) ≤ (S.L : ℝ) ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (zero_le_one.trans hL₁) hL₁
  have hq : (S.L : ℝ) ^ 2 * u ≤ c' := by
    have h₁ : u * ((S.L : ℝ) ^ 2 + 1) ≤ c' := (le_div_iff₀ (by positivity)).1 huL
    linarith only [h₁, hu, show u * ((S.L : ℝ) ^ 2 + 1) = (S.L : ℝ) ^ 2 * u + u by ring]
  have hsmall : (1 + C') * (C * (8 * summationC1 S.L (1 / 2) (δ / 2) * s)) ≤ 1 / 256 := by
    have h₁ : s * (256 * (M₀ + 1)) ≤ 1 := (le_div_iff₀ (by positivity)).1 hsM
    have h₂ : (1 + C') * (C * (8 * summationC1 S.L (1 / 2) (δ / 2) * s)) = M₀ * s := by rw [hM₀]; ring
    rw [h₂]
    linarith only [h₁, hs, show s * (256 * (M₀ + 1)) = 256 * (M₀ * s) + 256 * s by ring]
  obtain ⟨p, hp, hpr⟩ := hPU
  have hB' : D''.PlaqDevLE E ((S.L : ℝ) ^ 2 * u / (S.L : ℝ) ^ 2) B := by rwa [mul_div_cancel_left₀ u hL₂.ne']
  have hzero (x : Site S.size) : ∀ v ∈ T, (0 : ℝ) ≤ D₀.siteDist x v := fun v _ ↦ D₀.siteDist_nonneg x v
  have hexp : A * Real.exp (-(γ * 0)) = A := by rw [mul_zero, neg_zero, Real.exp_zero, mul_one]
  have hout : ∀ i (hi : i ≤ S.k), ∀ b ∈ D'.layerBonds i hi ∩ S.bondsWithin i hi W, (S.cells i hi).centre b.2 ∉ T → V₂ i b.1 b.2 = V₁ i b.1 b.2 ∨ ∀ r : ℝ, (∀ v ∈ T, r ≤ D₀.siteDist ((S.cells i hi).centre b.2) v) →
      ∃ (t : ℝ) (P U : Config N S.size) (H : Form1 N S.size), 0 ≤ t ∧ t ≤ ρ₁ ∧ t ≤ ρ₂ ∧ t ≤ 1 / 16 ∧ t ≤ K' * A * Real.exp (-(γ * r)) ∧
        V₁ i b.1 b.2 = S.complexAverage i hi P b.1 b.2 ∧ V₂ i b.1 b.2 = S.complexAverage i hi (D.gaugedMove H U) b.1 b.2 ∧ D.PlainOuterPatch G P U H hi b ρ₁ ρ₂ t := by
    intro i hi b hb hbT
    rcases hdat i hi b hb hbT with heq | ⟨hbD, hbm, hbE, hblock, hv₁, hv₂⟩
    · exact Or.inl heq
    refine Or.inr fun r hr ↦ ?_
    have hmv : G.IsMoveOn {b} (Z.data.toComplex i) s (D.linkData (S.complexAverages P) 0 P i) := by
      intro a ha
      obtain rfl : a = b := mem_singleton.1 ha
      obtain ⟨Q, hQ, hQs, hQe⟩ := he₁.1 i hi a hb
      refine ⟨Q, hQ, hQs, ?_⟩
      rw [D.linkData_of_notMem (i := i) hi hbD, DomainSeq.gaugedMove_zero, ← hv₁]
      exact hQe
    obtain ⟨t, ht, ht₁, ht₂, ht₃, htr, hpa⟩ := hpatch rfl h11 hmT D D'' D₀ hRM hRM₀ hD (E := E) (T := T) (P := P) (U := U) (V₀ := P) (Z := Z.data) (V₁ := B) (V₂ := B) (H := H) (p₁ := fun _ ↦ u) (p₂ := fun _ ↦ u) (p := p) (q := (S.L : ℝ) ^ 2 * u) (t₀ := A) (A := A) (γ := γ) (s := s)
      hP hU hp (by positivity) hq hB' hB' hΩ (fun x _ ↦ ⟨⟨by linarith only [hu₈], mul_le_mul_of_nonneg_right hLL hu⟩, by linarith only [hu₈], mul_le_mul_of_nonneg_right hLL hu⟩) hA hAc' hA hγ hγ₁
      (fun x hx ↦ ⟨(hpr x hx 0 (hzero x)).trans_eq hexp, hpr x hx⟩) (fun a ha ↦ ⟨(hH a ha).1, ((hH a ha).2 0 (hzero a.2)).trans_eq hexp, (hH a ha).2⟩) hs₈ hbD hbm hbE hblock hmv r hr
    exact ⟨t, P, U, H, ht, ht₁, ht₂, ht₃, htr, hv₁, hv₂, hpa⟩
  have hmain (d : Site S.size → ℝ) (hd : ∀ x ∈ W, ∀ v ∈ T, d x ≤ D₀.siteDist x v) := hstep rfl hmT D D' D₀ hD' (W := W) (T := T) (Z := Z) (V := V₀) (δ := δ) (C := C) (C' := C') (s := s) (γ := γ) (A := K' * A) (F := F) (w := w) hmap hδ hC hC' hRM' hϱ hs (by linarith only [hs₈]) hsmall hγ hγδ (mul_nonneg hK'₀ hA) he₁ he₂ hout hd
  refine ⟨_, _, fun x ↦ S.spacing (D'.toDomSeq.sc x) * ‖fun μ ↦ DomainSeq.relativeForm S W (F (D'.centredRows W Z V₁)) (F (D'.centredRows W Z V₂)) (w (D'.centredRows W Z V₁)) μ x‖ + ‖((w (D'.centredRows W Z V₂) x * (w (D'.centredRows W Z V₁) x)⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ) - 1‖,
    ⟨(hmain (fun _ ↦ 0) fun x _ ↦ hzero x).toIsFormMove, fun x _ ↦ le_rfl⟩, fun x hx r hr ↦ ?_⟩
  refine ((hmain (fun y ↦ if y = x then r else 0) fun y _ v hv ↦ ?_).size_le x hx).trans ?_
  · by_cases hyx : y = x
    · rw [ite_eq_left hyx, hyx]
      exact hr v hv
    · rw [ite_eq_right hyx]
      exact D₀.siteDist_nonneg y v
  rw [ite_eq_left rfl]
  have h₁ : Real.exp γ ≤ Real.exp 1 := Real.exp_le_exp.2 hγ₁
  have h₂ : 2 * s + K₀ * (K' * A) ≤ (2 + K₀ * K') * (s + A) := by
    have h₃ : 0 ≤ K₀ * K' * s := by positivity
    linarith only [h₃, hA, show (2 + K₀ * K') * (s + A) = 2 * s + K₀ * (K' * A) + (2 * A + K₀ * K' * s) by ring]
  calc 20 * ((1 + C') * (C * (8 * summationC1 S.L (1 / 2) (δ / 2) * ((2 * s + K₀ * (K' * A)) * Real.exp γ * Real.exp (-(γ / 2 * r))))))
      = 20 * M₀ * ((2 * s + K₀ * (K' * A)) * Real.exp γ) * Real.exp (-(γ / 2 * r)) := by rw [hM₀]; ring
    _ ≤ 20 * M₀ * ((2 + K₀ * K') * (s + A) * Real.exp 1) * Real.exp (-(γ / 2 * r)) := by gcongr
    _ = 20 * M₀ * (2 + K₀ * K') * Real.exp 1 * (s + A) * Real.exp (-(γ / 2 * r)) := by ring
    _ ≤ (20 * M₀ * (2 + K₀ * K') * Real.exp 1 + 1) * (s + A) * Real.exp (-(γ / 2 * r)) := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (add_nonneg hs hA)) (Real.exp_pos _).le

end CoreLean.WilsonLoop

end
