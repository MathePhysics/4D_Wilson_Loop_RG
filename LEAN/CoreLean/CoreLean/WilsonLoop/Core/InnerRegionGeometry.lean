module

public import CoreLean.WilsonLoop.Core.BoundaryBondDistance
public import CoreLean.WilsonLoop.Core.LocalisedSequenceCollar
public import CoreLean.WilsonLoop.Core.ThirdLinkSupport

@[expose] public section

/-!
# The part of the region of a boundary field in the treated components

Core, the proof of `lem:chain-boundary-fields`, the set `𝖸_b`: the part of `𝖸 = cl(Λ_m ∖ Λ_{m+1})` in the treated components of an operation and in the set of sites of the third link. The sequence localised to it lies in the sequence
of the third link, the boundary of `Ω_{m+1}` stays away from its edge, and the bonds of `𝖲_{m+1}` are far from the bonds on which the two sequences differ.

* `Label.Formation.innerRegion_geometry`: these properties, in the form of the hypotheses of `MinimiserConstants.IsMinimalOrbit.exists_localBoundaryField`.
-/

open scoped Classical

noncomputable section

namespace CoreLean.WilsonLoop

open Lattices Blocks Cubes CubeGrid SmallFieldBlocks

variable {N : ℕ} {G : GaugeGroup N} {C : CubeSystem}

/-- **The geometry of `𝖸_b`** (Core, `lem:chain-boundary-fields`, hypothesis (a) with the second property of `lem:localised-background`). Let `Y₁` be a union of cubes of the side `L^{-1} M a_n` which contains every treated component which it meets, with the
distance of one such cube to its complement. Let `Y` be the part of `𝖸` of the orders `m`, `m + 1` in the treated components, in `Y₁`, and in the support of the links. Then the sequence localised to `Y` has the properties which the boundary
field needs, and a bond of `𝖲_{m+1}` in `Y` is at a distance of at least `M₂ R_{m+1}` from all bonds of its layers which are not bonds of the layer `m + 1` at `Ω_{m+1}` or of the layer `m` away from `Ω_{m+1}`. -/
theorem Label.Formation.innerRegion_geometry (𝔟 : BoundaryParams C G) (hL : 28 ≤ C.L) (hM : (C.L + 9) * C.M₂ ≤ C.M) {n : ℕ} {ℓ : Label C n} (f : ℓ.Formation) (ρ : ℓ.RChoice) {Y₁ : Finset (Site C.size)}
    (hYu : (C.grid (C.eM - 1 + n) (C.eM_sub_one_add_le ℓ.ord_le)).IsUnion Y₁) (hYX : ∀ X ∈ ρ.treated, ((C.pi n ℓ.ord_le).unionSites X ∩ Y₁).Nonempty → (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁)
    (hYd : DistGE (C.L ^ (C.eM - 1 + n)) (ρ.region ∩ Y₁) Y₁ᶜ) {m : ℕ} (hmn : m + 1 ≤ n) (hm : m + 1 ≤ C.k) {Y : Finset (Site C.size)} (hY : Y = ℓ.boundaryRegion m ∩ ρ.region ∩ (Y₁ ∩ ℓ.linkSupport))
    {D' : DomainSeq C.toScales 𝔟.eMc 𝔟.heMc 27} (hD' : D' = ℓ.toDomainSeq.boundarySeq 𝔟.toBoundaryNumbers Y m hm) :
    (∃ hg : 1 + (m + 1) ≤ C.mT + C.k, (C.grid (1 + (m + 1)) hg).IsUnion Y) ∧ (∃ hg : 𝔟.eMc + 1 ≤ C.mT + C.k, (C.grid (𝔟.eMc + 1) hg).IsUnion Y) ∧
      D'.Ω (m + 2) = ∅ ∧ D'.Ω (m + 1) ⊆ ℓ.Ω (m + 1) ∧ (∀ j, D'.Ω j ⊆ (ℓ.labelSeqOn 𝔟 Y₁).Ω j) ∧
      (∀ x ∈ Y, x ∈ (ℓ.labelSeqOn 𝔟 Y₁).Ω m ∧ x ∉ (ℓ.labelSeqOn 𝔟 Y₁).Ω (m + 2) ∧ (x ∈ ℓ.Ω (m + 1) ↔ x ∈ (ℓ.labelSeqOn 𝔟 Y₁).Ω (m + 1))) ∧
      DistGE (C.L ^ (m + 1)) ((ℓ.Ω (m + 1) ∩ Y) \ D'.Ω (m + 1)) (Y \ ℓ.Ω (m + 1)) ∧
      ∀ b : Fin 4 × Site (C.cellNum m), C.fineBond m (Nat.le_of_succ_le hm) b ∈ f.boundaryBonds (m + 1) → (C.cells m (Nat.le_of_succ_le hm)).centre b.2 ∈ Y →
        b ∈ C.bondsMeeting m (Nat.le_of_succ_le hm) (D'.Ω m) ∧ C.bondCells (Nat.le_of_succ_le hm) b ⊆ Y ∧
        ∃ Sb : ∀ j, j ≤ C.k → Finset (Fin 4 × Site (C.cellNum j)),
          (∀ j (hj : j ≤ C.k), ∀ a ∈ D'.layerBonds j hj ∩ C.bondsWithin j hj Y, a ∉ Sb j hj → (j = m + 1 ∧ a ∈ C.bondsMeeting j hj (ℓ.Ω (m + 1))) ∨ (j = m ∧ a ∉ C.bondsMeeting j hj (ℓ.Ω (m + 1)))) ∧
          ∀ x ∈ C.bondCells (Nat.le_of_succ_le hm) b, ∀ j (hj : j ≤ C.k), ∀ a ∈ Sb j hj, ((C.M₂ * C.R (m + 1) : ℕ) : ℝ) ≤ D'.siteDist (bc D'.toDomSeq x) ((C.cells j hj).centre a.2) := by
  have hLp : 0 < C.L := C.L_pos
  have hmk : m ≤ C.k := Nat.le_of_succ_le hm
  have hn : 1 ≤ n := (Nat.succ_pos m).trans_le hmn
  have he₂ : 𝔟.eMc + 2 ≤ C.eM := 𝔟.eMc_add_two_le
  have hemT : C.eM ≤ C.mT := C.eM_le_mT
  have hple {a b : ℕ} (h : a ≤ b) : C.L ^ a ≤ C.L ^ b := Nat.pow_le_pow_right hLp h
  -- the numbers
  obtain ⟨Q, hQ⟩ : ∃ Q : ℕ, Q = C.L ^ (m + 1) := ⟨_, rfl⟩
  have hQ₀ : 0 < Q := by rw [hQ]; exact pow_pos hLp _
  obtain ⟨c, hc⟩ : ∃ c : ℕ, c = C.L ^ 𝔟.eMc := ⟨_, rfl⟩
  have hc₀ : 0 < c := by rw [hc]; exact pow_pos hLp _
  have hMc : 784 * c ≤ C.M := by
    calc 784 * c ≤ C.L ^ 2 * c := Nat.mul_le_mul_right _ (by nlinarith only [hL])
      _ = C.L ^ (𝔟.eMc + 2) := by rw [hc, pow_add, mul_comm]
      _ ≤ C.M := hple he₂
  have hR₀ : 0 < C.R (m + 1) := pow_pos hLp _
  have hnum : 4 * (C.M₂ * C.R (m + 1)) + 20 * c + 6 ≤ C.M * C.R (m + 1) := by
    have h₁ : 37 * (C.M₂ * C.R (m + 1)) ≤ C.M * C.R (m + 1) := by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ ((Nat.mul_le_mul_right _ (by omega)).trans hM)
    have h₂ : 784 * c ≤ C.M * C.R (m + 1) := hMc.trans (Nat.le_mul_of_pos_right _ hR₀)
    omega
  obtain ⟨A, hA⟩ : ∃ A : ℕ, A = C.M * C.R (m + 1) * C.L ^ (m + 1) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℕ, B = C.M₂ * C.R (m + 1) * C.L ^ (m + 1) := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℕ, T = 20 * C.L ^ 𝔟.eMc * C.L ^ (m + 1) := ⟨_, rfl⟩
  have hAB : 4 * B + T + 6 * Q ≤ A := by
    have h := Nat.mul_le_mul_right (C.L ^ (m + 1)) hnum
    rw [hA, hB, hT, hQ]
    refine (le_of_eq ?_).trans h
    rw [hc]
    ring
  have hAn : A ≤ C.M * C.R n * C.L ^ n := by rw [hA]; exact C.M_mul_R_mul_pow_le hmn ℓ.ord_le
  have hTn : T < C.L ^ (C.eM - 1 + n) := by
    have h₁ : C.L ^ (𝔟.eMc + 1 + (m + 1)) ≤ C.L ^ (C.eM - 1 + n) := hple (by omega)
    have h₂ : 20 * C.L ^ 𝔟.eMc * C.L ^ (m + 1) < C.L ^ (𝔟.eMc + 1 + (m + 1)) := by
      rw [pow_add C.L (𝔟.eMc + 1) (m + 1), pow_succ C.L 𝔟.eMc, mul_comm (C.L ^ 𝔟.eMc) C.L]
      exact Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos hLp _)) (pow_pos hLp _)
    rw [hT]
    exact h₂.trans_le h₁
  have hT₀ (h : m = 0) : T + 3 * Q ≤ C.L ^ C.eM * C.L := by
    subst h
    rw [hT, hQ, ← hc, zero_add, pow_one]
    have h₁ : 784 * c ≤ C.L ^ C.eM := hMc
    calc 20 * c * C.L + 3 * C.L = (20 * c + 3) * C.L := by ring
      _ ≤ C.L ^ C.eM * C.L := Nat.mul_le_mul_right _ (by omega)
  have hdepth {j : ℕ} (hj : j ≤ m + 1) : minimalDepth C.toScales 𝔟.eMc 𝔟.M₁ j ≤ T := by
    rw [hT]
    exact (minimalDepth_le_twenty_mul (S := C.toScales) 𝔟.M₁_le j).trans (Nat.mul_le_mul_left _ (hple hj))
  -- the points of `Y`
  have hYm {x : Site C.size} (hx : x ∈ Y) : x ∈ ℓ.boundaryRegion m ∧ x ∈ ρ.region ∧ x ∈ Y₁ ∧ x ∈ ℓ.linkSupport := by
    rw [hY] at hx
    obtain ⟨h₁, h₂⟩ := Finset.mem_inter.1 hx
    exact ⟨(Finset.mem_inter.1 h₁).1, (Finset.mem_inter.1 h₁).2, (Finset.mem_inter.1 h₂).1, (Finset.mem_inter.1 h₂).2⟩
  have hYΛ {x : Site C.size} (hx : x ∈ Y) : x ∈ ℓ.Λ m ∧ x ∉ ℓ.Λ (m + 1) :=
    ⟨(mem_boundaryRegion.1 (hYm hx).1).1.1, (mem_boundaryRegion.1 (hYm hx).1).2⟩
  have hYΩ {x : Site C.size} (hx : x ∈ Y) : x ∈ ℓ.Ω m := ℓ.Λ_subset_Ω m (hYΛ hx).1
  -- a point outside `Y` near `Ω_{m+1}` is not cut off by the support of the links
  have hout {z : Site C.size} (hz : z ∉ Y) (h₀ : m = 0 → ∃ u ∈ ℓ.Ω (m + 1), dinf z u ≤ C.L ^ C.eM * C.L) : ¬(z ∈ ℓ.boundaryRegion m ∧ z ∈ ρ.region ∧ z ∈ Y₁) := by
    rintro ⟨h₁, h₂, h₃⟩
    refine hz ?_
    rw [hY]
    refine Finset.mem_inter.2 ⟨Finset.mem_inter.2 ⟨h₁, h₂⟩, Finset.mem_inter.2 ⟨h₃, ?_⟩⟩
    rcases Nat.eq_zero_or_pos m with h | h
    · obtain ⟨u, hu, hzu⟩ := h₀ h
      subst h
      exact ℓ.mem_linkSupport_of_dinf_le hn hu hzu
    · exact ℓ.Ω_one_subset_linkSupport hn (ℓ.Λ_subset_Ω_one h (ℓ.boundaryRegion_subset m h₁))
  have hregion {x z : Site C.size} (hx : x ∈ ρ.region) (hz : z ∈ ℓ.boundaryRegion m) (hz' : z ∉ ρ.region) : A ≤ dinf x z - 1 :=
    hAn.trans (ρ.distGE_region x hx z (Finset.mem_sdiff.2 ⟨Finset.mem_compl.2 fun h ↦ (mem_boundaryRegion.1 hz).2 (ℓ.Λ_anti hmn h), hz'⟩))
  have hD'₁ {j : ℕ} (hj : j ≤ m + 1) : D'.Ω j = ℓ.Ω j ∩ minimalDomain C.toScales 𝔟.eMc 𝔟.M₁ Y j := by rw [hD']; exact DomainSeq.localisedSeq_Ω_of_le hj
  have hD'₂ {j : ℕ} (hj : m + 1 < j) : D'.Ω j = ∅ := by rw [hD']; exact DomainSeq.localisedSeq_Ω_of_lt hj
  have hD₁ {j : ℕ} (hj : j ≤ n) : (ℓ.labelSeqOn 𝔟 Y₁).Ω j = ℓ.Ω j ∩ minimalDomain C.toScales 𝔟.eMc 𝔟.M₁ Y₁ j := DomainSeq.localisedSeq_Ω_of_le hj
  have hYY : Y ⊆ Y₁ := fun x hx ↦ (hYm hx).2.2.1
  have hmin {j : ℕ} (hj : j ≤ m + 1) {x : Site C.size} (hx : x ∈ Y) : x ∈ minimalDomain C.toScales 𝔟.eMc 𝔟.M₁ Y₁ j := by
    refine WilsonLoop.mem_minimalDomain_of_distGE (by omega) fun z hz w hw ↦ ?_
    obtain rfl := Finset.mem_singleton.1 hw
    have h := hYd w (Finset.mem_inter.2 ⟨(hYm hx).2.1, hYY hx⟩) z hz
    rw [dinf_comm] at h
    have := hdepth hj
    omega
  have hunion {e : ℕ} (he : e ≤ C.mT + C.k) (h₁ : e ≤ C.eM + m) (h₂ : e ≤ C.eM - 1 + n) (h₃ : m = 0 → e ≤ C.eM) : (C.grid e he).IsUnion Y := by
    have hdvd {j : ℕ} (hj : j ≤ n) (h : m ≤ j) : (C.grid e he).side ∣ (C.pi j (hj.trans ℓ.ord_le)).side := Scales.grid_side_dvd _ _ (by omega)
    have uΛ {j : ℕ} (hj : j ≤ n) (h : m ≤ j) : (C.grid e he).IsUnion (ℓ.Λ j) := (ℓ.isUnion_Λ j hj).of_dvd (hdvd hj h)
    have uρ : (C.grid e he).IsUnion ρ.region := ρ.isUnion_region.of_dvd (hdvd le_rfl (by omega))
    have uY : (C.grid e he).IsUnion Y₁ := hYu.of_dvd (Scales.grid_side_dvd _ _ h₂)
    rcases Nat.eq_zero_or_pos m with h | h
    · have h1k : 1 ≤ C.k := hn.trans ℓ.ord_le
      rw [hY]
      refine ((((uΛ (by omega) le_rfl).inter ((CubeSystem.isUnion_enlargeROne h1k (ℓ.Ω 1)).of_dvd ?_)).sdiff (uΛ hmn m.le_succ)).inter uρ).inter (uY.inter ((ℓ.isUnion_linkSupport (h₃ h))))
      exact (hdvd hn (by omega)).trans (C.pi_side_dvd_r h1k)
    · have hYe : Y = (ℓ.Λ m \ ℓ.Λ (m + 1)) ∩ ρ.region ∩ Y₁ := by
        rw [hY, ℓ.boundaryRegion_of_one_le h, ← Finset.inter_assoc]
        exact Finset.inter_eq_left.2 fun x hx ↦ ℓ.Ω_one_subset_linkSupport hn (ℓ.Λ_subset_Ω_one h (Finset.mem_sdiff.1 (Finset.mem_inter.1 (Finset.mem_inter.1 hx).1).1).1)
      rw [hYe]
      exact (((uΛ (by omega) le_rfl).sdiff (uΛ hmn m.le_succ)).inter uρ).inter uY
  have hkn : n ≤ C.k := ℓ.ord_le
  refine ⟨⟨by omega, hunion _ (by omega) (by omega) (by omega)⟩, ⟨by omega, hunion _ (by omega) (by omega) (by omega)⟩, hD'₂ (by omega), ?_, fun j ↦ ?_, fun x hx ↦ ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [hD'₁ le_rfl]
    exact Finset.inter_subset_left
  · rcases le_or_gt j (m + 1) with hj | hj
    · rw [hD'₁ hj, hD₁ (hj.trans hmn)]
      exact Finset.inter_subset_inter_left (minimalDomain_mono hYY j)
    · rw [hD'₂ hj]
      exact Finset.empty_subset _
  · rw [hD₁ (by omega)]
    exact Finset.mem_inter.2 ⟨hYΩ hx, hmin m.le_succ hx⟩
  · exact fun h ↦ (hYΛ hx).2 (ℓ.Ω_succ_subset_Λ (m + 1) (DomainSeq.localisedSeq_Ω_subset (m + 2) h))
  · rw [hD₁ hmn, Finset.mem_inter]
    exact ⟨fun h ↦ ⟨h, hmin le_rfl hx⟩, fun h ↦ h.1⟩
  · -- the boundary of `Ω_{m+1}` is far from the complement of `Y`
    intro x hx y hy
    obtain ⟨hx₁, hx₂⟩ := Finset.mem_sdiff.1 hx
    obtain ⟨hxΩ, hxY⟩ := Finset.mem_inter.1 hx₁
    obtain ⟨hyY, hyΩ⟩ := Finset.mem_sdiff.1 hy
    by_contra hlt
    rw [← hQ] at hlt
    refine hx₂ ?_
    rw [hD'₁ le_rfl]
    refine Finset.mem_inter.2 ⟨hxΩ, WilsonLoop.mem_minimalDomain_of_distGE (by omega) fun z hz w hw ↦ ?_⟩
    obtain rfl := Finset.mem_singleton.1 hw
    by_contra hzw
    have hd := hdepth (le_refl (m + 1))
    have hzw' : dinf z w ≤ T := by omega
    have hcase := hout (Finset.mem_compl.1 hz) fun h ↦ ⟨w, hxΩ, hzw'.trans ((Nat.le_add_right _ _).trans (hT₀ h))⟩
    have hzw₂ : dinf w z ≤ T := (dinf_comm w z).trans_le hzw'
    by_cases h₁ : z ∈ ℓ.boundaryRegion m
    · by_cases h₂ : z ∈ ρ.region
      · have h := hYd w (Finset.mem_inter.2 ⟨(hYm hxY).2.1, hYY hxY⟩) z (Finset.mem_compl.2 fun h₃ ↦ hcase ⟨h₁, h₂, h₃⟩)
        omega
      · have h := hregion (hYm hxY).2.1 h₁ h₂
        omega
    · by_cases h₂ : z ∈ ℓ.Λ m
      · by_cases h₃ : z ∈ ℓ.Λ (m + 1)
        · have h : C.M * C.R (m + 1) * C.L ^ (m + 1) ≤ dinf z y - 1 := f.distGE_Λ_compl_Ω (Nat.succ_pos m) hmn z h₃ y (Finset.mem_compl.2 hyΩ)
          rw [← hA] at h
          have ht : dinf z y ≤ dinf z w + dinf w y := dinf_triangle z w y
          omega
        · have h₄ : z ∉ C.enlargeROne (ℓ.Ω 1) := fun h ↦ h₁ (mem_boundaryRegion.2 ⟨⟨h₂, h⟩, h₃⟩)
          have h1k : 1 ≤ C.k := hn.trans hkn
          rcases Nat.eq_zero_or_pos m with h | h
          · subst h
            rw [CubeSystem.enlargeROne_of_one_le h1k] at h₄
            have h : 1 * (C.r 1 h1k).side ≤ dinf w z - 1 := distGE_enlargeSites_compl (C.r 1 h1k) 1 (ℓ.Ω 1) w hxΩ z (Finset.mem_compl.2 h₄)
            rw [one_mul, C.r_side h1k] at h
            change A = C.M * C.R 1 * C.L ^ 1 at hA
            omega
          · exact h₄ (CubeSystem.subset_enlargeROne _ (ℓ.Λ_subset_Ω_one h h₂))
      · have h : C.M * C.R (m + 1) * C.L ^ (m + 1) ≤ dinf w z - 1 := f.distGE_Ω_succ_compl_Λ hmn w hxΩ z (Finset.mem_compl.2 h₂)
        rw [← hA] at h
        omega
  · -- the bonds of `𝖲_{m+1}`
    intro b hb hbY
    obtain ⟨p, hp⟩ : ∃ p : Site C.size, p = (C.cells m hmk).centre b.2 := ⟨_, rfl⟩
    rw [← hp] at hbY
    have hmQ : C.L ^ m ≤ Q := by rw [hQ]; exact hple m.le_succ
    have hstep : dinf p ((C.cells m hmk).centre (b.2 + unit _ b.1)) ≤ C.L ^ m := by
      rw [hp]
      exact ((C.cells m hmk).dinf_centre_add_unit_le b.2 b.1).trans_eq (C.cells_side m hmk)
    -- an end in `Ω_{m+1}`
    obtain ⟨u, hu, hpu⟩ : ∃ u ∈ ℓ.Ω (m + 1), dinf p u ≤ C.L ^ m := by
      obtain ⟨b', hb', he⟩ : ∃ b' : Fin 4 × Site (C.cellNum m), b' ∈ C.bondsMeeting m hmk (ℓ.Ω (m + 1)) ∧ C.fineBond m hmk b' = C.fineBond m hmk b := by
        obtain ⟨-, -, hk', b', hb', he⟩ := f.exists_of_mem_boundaryBonds hb
        exact ⟨b', hb', he⟩
      have e₁ : (C.fineBond m hmk b').1 = (C.fineBond m hmk b).1 := congrArg Prod.fst he
      have e₂ : (C.fineBond m hmk b').2 = (C.fineBond m hmk b).2 := congrArg Prod.snd he
      have e₃ : b'.2 = b.2 :=
        (CubeGrid.cubeOf_centre (g := C.cells m hmk) b'.2).symm.trans ((congrArg (C.cells m hmk).cubeOf e₂).trans (CubeGrid.cubeOf_centre (g := C.cells m hmk) b.2))
      obtain rfl : b' = b := Prod.ext e₁ e₃
      rcases Scales.mem_bondsMeeting.1 hb' with h | h
      · exact ⟨p, hp ▸ h, (dinf_self p).trans_le (Nat.zero_le _)⟩
      · exact ⟨_, h, hstep⟩
    -- the component of the bond
    obtain ⟨X, hX, hpX⟩ := ρ.mem_region.1 (hYm hbY).2.1
    have hXY : (C.pi n ℓ.ord_le).unionSites X ⊆ Y₁ := hYX X hX ⟨p, Finset.mem_inter.2 ⟨hpX, hYY hbY⟩⟩
    have hpX' : (C.fineBond m hmk b).2 ∈ (C.pi n ℓ.ord_le).unionSites X := by
      change (C.cells m hmk).centre b.2 ∈ (C.pi n ℓ.ord_le).unionSites X
      rwa [← hp]
    have hfar {z : Site C.size} (hz : z ∉ Y) (h₀ : m = 0 → ∃ u ∈ ℓ.Ω (m + 1), dinf z u ≤ C.L ^ C.eM * C.L) : A ≤ dinf p z + 3 * B + Q := by
      have hz' : z ∉ ℓ.boundaryRegion (m + 1 - 1) ∩ (C.pi n ℓ.ord_le).unionSites X := fun h ↦
        hout hz h₀ ⟨(Finset.mem_inter.1 h).1, ρ.unionSites_subset_region hX (Finset.mem_inter.1 h).2, hXY (Finset.mem_inter.1 h).2⟩
      have h : (C.r (m + 1) hm).side ≤ dinf (C.fineBond m hmk b).2 z + 3 * (C.m (m + 1) hm).side + C.L ^ (m + 1) :=
        f.side_le_dinf_add_of_mem_component hM ρ hX hm hb hpX' hz'
      rw [C.r_side hm, C.m_side hm, ← hA, ← hB, ← hQ] at h
      change A ≤ dinf ((C.cells m hmk).centre b.2) z + 3 * B + Q at h
      rwa [← hp] at h
    have hcell {x : Site C.size} (hx : x ∈ C.bondCells hmk b) : dinf p x ≤ 2 * Q := by
      have hside : (C.cells m hmk).side = C.L ^ m := C.cells_side m hmk
      have h₁ : dinf x ((C.cells m hmk).centre ((C.cells m hmk).cubeOf x)) ≤ C.L ^ m := ((C.cells m hmk).dinf_centre_cubeOf_le x).trans (by rw [hside]; omega)
      have h₂ : dinf p ((C.cells m hmk).centre ((C.cells m hmk).cubeOf x)) ≤ C.L ^ m := by
        rcases Scales.mem_bondCells.1 hx with h | h
        · rw [h, ← hp, dinf_self]
          exact Nat.zero_le _
        · rw [h]
          exact hstep
      have h₃ : dinf p x ≤ dinf p ((C.cells m hmk).centre ((C.cells m hmk).cubeOf x)) + dinf ((C.cells m hmk).centre ((C.cells m hmk).cubeOf x)) x := dinf_triangle _ _ _
      rw [dinf_comm ((C.cells m hmk).centre ((C.cells m hmk).cubeOf x)) x] at h₃
      omega
    have hcells : C.bondCells hmk b ⊆ Y := fun x hx ↦ by
      by_contra hxY
      have h₁ := hcell hx
      have h₂ := hfar hxY fun h ↦ ⟨u, hu, by
        have h₃ : dinf x u ≤ dinf x p + dinf p u := dinf_triangle _ _ _
        rw [dinf_comm x p] at h₃
        have := hT₀ h
        omega⟩
      omega
    have hsc (x : Site C.size) : D'.toDomSeq.sc x ≤ m + 1 := by
      by_contra! h
      have h' : x ∈ D'.Ω (m + 2) := (D'.toDomSeq.mem_iff x (m + 2)).2 (by omega)
      rw [hD'₂ (by omega)] at h'
      exact Finset.notMem_empty _ h'
    refine ⟨?_, hcells, fun j hj ↦ (D'.layerBonds j hj ∩ C.bondsWithin j hj Y).filter fun a ↦ ¬((j = m + 1 ∧ a ∈ C.bondsMeeting j hj (ℓ.Ω (m + 1))) ∨ (j = m ∧ a ∉ C.bondsMeeting j hj (ℓ.Ω (m + 1)))), fun j hj a ha ha' ↦ ?_, fun x hx j hj a ha ↦ ?_⟩
    · refine Scales.mem_bondsMeeting.2 (.inl ?_)
      rw [← hp, hD'₁ m.le_succ]
      refine Finset.mem_inter.2 ⟨hYΩ hbY, WilsonLoop.mem_minimalDomain_of_distGE (by omega) fun z hz w hw ↦ ?_⟩
      obtain rfl := Finset.mem_singleton.1 hw
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [h, minimalDepth_zero]
        exact Nat.zero_le _
      · have h₁ := hfar (Finset.mem_compl.1 hz) fun h' ↦ absurd h' h.ne'
        rw [dinf_comm] at h₁
        have := hdepth m.le_succ
        omega
    · by_contra h
      exact ha' (Finset.mem_filter.2 ⟨ha, h⟩)
    · obtain ⟨ha₁, ha₂⟩ := Finset.mem_filter.1 ha
      obtain ⟨hal, haY⟩ := Finset.mem_inter.1 ha₁
      obtain ⟨hw₁, hw₂⟩ := Scales.mem_bondsWithin.1 haY
      have hdl := D'.mem_layerBonds.1 hal
      have hjm : j ≤ m := by
        have h₁ : j ≤ m + 1 := DomainSeq.le_of_mem_layerBonds (hD'₂ (by omega)) hal
        by_contra! h₂
        obtain rfl : j = m + 1 := by omega
        refine ha₂ (.inl ⟨rfl, Scales.mem_bondsMeeting.2 ?_⟩)
        rw [hD'₁ le_rfl] at hdl
        exact hdl.1.imp (fun h ↦ (Finset.mem_inter.1 h).1) fun h ↦ (Finset.mem_inter.1 h).1
      have hastep : dinf ((C.cells j hj).centre a.2) ((C.cells j hj).centre (a.2 + unit _ a.1)) ≤ Q := by
        refine (((C.cells j hj).dinf_centre_add_unit_le a.2 a.1).trans_eq (C.cells_side j hj)).trans ?_
        rw [hQ]
        exact hple (by omega)
      -- an end in `Ω_{j+1}` outside the next domain of the localised sequence
      obtain ⟨v, hva, hvΩ, hvD⟩ : ∃ v : Site C.size, dinf v ((C.cells j hj).centre a.2) ≤ Q ∧ v ∈ ℓ.Ω (j + 1) ∧ v ∉ D'.Ω (j + 1) := by
        rcases hjm.lt_or_eq with h | rfl
        · exact ⟨_, (dinf_self _).trans_le (Nat.zero_le _), ℓ.toDomainSeq.Ω_anti (by omega : j + 1 ≤ m) (hYΩ hw₁), hdl.2.1⟩
        · have h₁ : a ∈ C.bondsMeeting j hj (ℓ.Ω (j + 1)) := by
            by_contra h
            exact ha₂ (.inr ⟨rfl, h⟩)
          rcases Scales.mem_bondsMeeting.1 h₁ with h | h
          · exact ⟨_, (dinf_self _).trans_le (Nat.zero_le _), h, hdl.2.1⟩
          · exact ⟨_, (dinf_comm _ _).trans_le hastep, h, hdl.2.2⟩
      obtain ⟨z, hz, hzv⟩ : ∃ z ∉ Y, dinf z v ≤ T := by
        by_contra! h
        refine hvD ?_
        rw [hD'₁ (by omega)]
        refine Finset.mem_inter.2 ⟨hvΩ, WilsonLoop.mem_minimalDomain_of_distGE (by omega) fun z hz w hw ↦ ?_⟩
        obtain rfl := Finset.mem_singleton.1 hw
        have h₁ := h z (Finset.mem_compl.1 hz)
        have := hdepth (by omega : j + 1 ≤ m + 1)
        omega
      have h₁ := hfar hz fun h ↦ ⟨v, by rwa [(by omega : m + 1 = j + 1)], hzv.trans ((Nat.le_add_right _ _).trans (hT₀ h))⟩
      have h₂ := hcell hx
      have h₃ : dinf x (bc D'.toDomSeq x) ≤ Q := by
        refine (dinf_bc_lt (S := D'.toDomSeq) x).le.trans ?_
        rw [hQ]
        exact hple (hsc x)
      have t₁ : dinf p z ≤ dinf p x + dinf x z := dinf_triangle _ _ _
      have t₂ : dinf x z ≤ dinf x (bc D'.toDomSeq x) + dinf (bc D'.toDomSeq x) z := dinf_triangle _ _ _
      have t₃ : dinf (bc D'.toDomSeq x) z ≤ dinf (bc D'.toDomSeq x) ((C.cells j hj).centre a.2) + dinf ((C.cells j hj).centre a.2) z := dinf_triangle _ _ _
      have t₄ : dinf ((C.cells j hj).centre a.2) z ≤ dinf ((C.cells j hj).centre a.2) v + dinf v z := dinf_triangle _ _ _
      rw [dinf_comm _ v, dinf_comm v z] at t₄
      have hfin : B ≤ dinf (bc D'.toDomSeq x) ((C.cells j hj).centre a.2) := by omega
      have hpos : (0 : ℝ) < (C.L : ℝ) ^ (m + 1) := pow_pos (Nat.cast_pos.2 hLp) _
      refine le_trans ?_ (D'.dinf_div_pow_le_siteDist (m := m + 1) (hD'₂ (Nat.lt_succ_self (m + 1))) (bc D'.toDomSeq x) ((C.cells j hj).centre a.2))
      rw [le_div_iff₀ hpos]
      rw [hB] at hfin
      exact_mod_cast hfin

end CoreLean.WilsonLoop

end
