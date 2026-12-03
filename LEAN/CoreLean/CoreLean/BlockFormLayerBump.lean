import CoreLean.BlockFormDirichletTest
import CoreLean.BumpField
import CoreLean.SFOneLayerFine
import CoreLean.SFConstraintBound
import CoreLean.SFGaugeTransfer
import CoreLean.TestFieldI
import CoreLean.ShortestPaths

/-! The transported bump construction uses the scale-specific cyclic coordinates
of the same fine lattice on which the Dirichlet propagator acts. -/

open Set

namespace CoreLean
namespace BlockFormDirichlet
namespace LayerBump

open Lattices SequenceAverages SequenceIndex SFBounds

variable (S : SeqDom)

local notation "Fine" => Site (SequenceAverages.N0 S)

lemma radius_pos {j : ℕ} (hj : 0 < j) : 1 ≤ rj S j := by
  have hp : 3 ≤ S.L ^ j := S.three_le_L.trans (by
    simpa only [pow_one] using Nat.pow_le_pow_right S.Lpos (show 1 ≤ j by omega))
  have hw := n_eq S j
  omega

lemma coarseSize_ge (j : ℕ) : 2 ≤ Kj S j := by
  unfold Kj
  have := pow_pos S.Lpos (S.mT + S.k - j)
  omega

private lemma trinv_add_unit {j : ℕ} (hj : j ≤ S.k) (x : Fine) (i : Fin 4) :
    trinv (S := S) j (x + unit _ i) = trinv (S := S) j x + Pi.single i 1 := by
  apply tr_injective hj
  rw [tr_trinv hj, tr_step hj, tr_trinv hj]

/-- The chosen endpoint is the initial endpoint when it belongs to the layer domain. -/
noncomputable def center (c : LBond S) : Tor (ellT S.L S.mT) := by
  classical
  exact if c.1.2.1 ∈ S.Ω c.scale then c.1.2.1 else S.bend c.scale c.1.2.1 c.1.2.2

/-- `true` selects the profile based at the terminal endpoint. -/
noncomputable def fromTerminal (c : LBond S) : Bool := by
  classical
  exact decide (c.1.2.1 ∉ S.Ω c.scale)

private lemma bend_eq_step (j : ℕ) (y : Tor (ellT S.L S.mT)) (i : Fin 4) :
    S.bend j y i = y + SequenceIndex.step S j i := by
  unfold SeqDom.bend
  congr 1
  funext ν
  simp [SequenceIndex.step, Pi.single_apply]

lemma center_mem_layer (c : LBond S) : center S c ∈ S.Ω c.scale := by
  classical
  unfold center
  split_ifs with hc
  · exact hc
  · rw [bend_eq_step]
    exact c.property.2.2.1.resolve_left hc

lemma center_mem_lattice (c : LBond S) : center S c ∈ S.TL c.scale := by
  classical
  unfold center
  split_ifs
  · exact c.property.2.1
  · intro ν
    change c.1.2.1 ν +
      (Pi.single c.1.2.2 ((sp S.L S.k c.scale : ℝ) : AddCircle (ellT S.L S.mT)) :
        Tor (ellT S.L S.mT)) ν ∈ _
    refine latC_add (c.property.2.1 ν) ?_
    by_cases h : ν = c.1.2.2
    · subst h
      simpa using (latC_mul (p := ellT S.L S.mT) (sp S.L S.k c.scale) 1)
    · rw [Pi.single_eq_of_ne h]
      simpa using (latC_mul (p := ellT S.L S.mT) (sp S.L S.k c.scale) 0)

/-- The manuscript's bump coefficients on a positive layer bond. At scale zero
the bump is the indicator of the bond. At other scales it is the existing
profile at the chosen endpoint, in the cyclic coordinates of that scale. -/
noncomputable def coefficient (c : LBond S) (i : Fin 4) (x : Fine) : ℝ := by
  classical
  exact if c.scale = 0 then
    if i = c.1.2.2 ∧ x = crd S 0 c.1.2.1 then 1 else 0
  else
    BumpField.phiR (rj S c.scale) (Kj S c.scale) c.1.2.2 (fromTerminal S c)
      (cr c.scale (crd S 0 (center S c))) i (trinv (S := S) c.scale x)

theorem coefficient_le (c : LBond S) (i : Fin 4) (x : Fine) :
    |coefficient S c i x| ≤ 160 := by
  classical
  unfold coefficient
  by_cases h : c.scale = 0
  · rw [ite_eq_left h]
    split_ifs <;> norm_num
  · rw [ite_eq_right h]
    exact BumpField.bump_le _ _ (radius_pos S (Nat.pos_of_ne_zero h)) (coarseSize_ge S _)
      _ _ _ _ _

theorem coefficient_diff (c : LBond S) (i κ : Fin 4) (x : Fine) :
    |coefficient S c i (x + unit _ κ) - coefficient S c i x| ≤
      1280 / (S.L ^ c.scale : ℝ) := by
  classical
  unfold coefficient
  by_cases h : c.scale = 0
  · rw [ite_eq_left h, ite_eq_left h, h, pow_zero]
    split_ifs <;> norm_num
  · rw [ite_eq_right h, ite_eq_right h]
    erw [trinv_add_unit S (j := c.scale) c.property.1 x κ]
    have hdiff := BumpField.bump_diff (rj S c.scale) (Kj S c.scale)
      (radius_pos S (Nat.pos_of_ne_zero h)) (coarseSize_ge S _) c.1.2.2
      (fromTerminal S c) (cr c.scale (crd S 0 (center S c))) i (trinv (S := S) c.scale x) κ
    have hn : BumpField.nn (rj S c.scale) = S.L ^ c.scale := n_eq S c.scale
    simpa only [hn, Nat.cast_pow] using hdiff

lemma ef_crd0 {y : Tor (ellT S.L S.mT)} (hy : y ∈ S.TL 0) :
    S.ef (crd S 0 y) = y := by
  rw [SeqDom.TL, ← range_emb (N := SequenceAverages.N0 S) S.Lpos (N0_eq S)] at hy
  obtain ⟨x, rfl⟩ := hy
  rw [crd_zero_emb]

lemma center_fine_inLat (c : LBond S) :
    Blocks.InLat S.L c.scale (crd S 0 (center S c)) := by
  apply (inLat_iff S.Lpos (N0_eq S) _).2
  change S.ef (crd S 0 (center S c)) ∈ _
  rw [ef_crd0 S (T_zero_of_mem S (center_mem_lattice S c))]
  exact center_mem_lattice S c

lemma tr_emb_cr {j : ℕ} (hj : j ≤ S.k) {y : Fine} (hy : Blocks.InLat S.L j y) :
    tr (S := S) j (MomentumTorus.emb (rj S j) (Kj S j) (cr j y)) = y := by
  have hLK := L_pow_mul_K (S := S) hj
  have hLpos : 0 < S.L ^ j := pow_pos S.Lpos _
  rw [tr_emb hj]
  funext i
  dsimp only [cr]
  obtain ⟨q, hq⟩ := dvd_val_of_isMul (S := S) (by rw [← hLK]; exact dvd_mul_right _ _) (hy i)
  have hqK : q < Kj S j := by
    have hlt := (y i).val_lt
    rw [hq, ← hLK] at hlt
    exact lt_of_mul_lt_mul_left hlt (Nat.zero_le _)
  rw [hq, Nat.mul_div_cancel_left _ hLpos, ZMod.val_natCast_of_lt hqK, ← hq, ZMod.natCast_zmod_val]

private lemma bump_block_fine {j : ℕ} (hj : j ≤ S.k) (y : TorusFourier.Tor (Kj S j))
    {x : Fine} (hx : trinv (S := S) j x ∈ BumpField.Delta (rj S j) (Kj S j) y) :
    x ∈ SmallFieldBlocks.Blk S.toDomSeq j
      (tr (S := S) j (MomentumTorus.emb (rj S j) (Kj S j) y)) := by
  classical
  obtain ⟨w, hw, he⟩ := Finset.mem_image.mp hx
  have hwBounds := (BumpField.mem_box (rj S j)).mp hw
  let o (i : Fin 4) := (w i + (rj S j : ℤ)).toNat
  have ho i : (o i : ℤ) = w i + rj S j := Int.toNat_of_nonneg (by linarith [(hwBounds i).1])
  have hw' : (fun i => (o i : ℤ) - rj S j) = w := funext fun i => by rw [ho]; ring
  have hoBound i : o i < S.L ^ j := by
    have hn := n_eq S j
    have hn' : (2 : ℤ) * rj S j + 1 = ((S.L ^ j : ℕ) : ℤ) := by exact_mod_cast hn
    exact_mod_cast (show (o i : ℤ) < ((S.L ^ j : ℕ) : ℤ) by
      rw [ho, ← hn']; linarith [(hwBounds i).2])
  have he' := congrArg (tr (S := S) j) he
  rw [tr_trinv hj] at he'
  have hφ := phi_tr (S := S) hj y o
  rw [hw'] at hφ
  change SmallFieldBlocks.phi S.toDomSeq j
    (tr (S := S) j (MomentumTorus.emb (rj S j) (Kj S j) y)) o =
      tr (S := S) j (BumpField.pos (rj S j) (Kj S j) y w) at hφ
  rw [← he', ← hφ]
  apply SmallFieldBlocks.phi_mem (S := S.toDomSeq) j hj (inLat_tr_emb (S := S) hj y)
  simp only [DiscretePoincare.box, Fintype.mem_piFinset, Finset.mem_range]
  change ∀ i, o i < S.L ^ j
  exact hoBound

/-- At positive scales the support of a bump consists of bonds of the correct
direction whose two fine endpoints lie in the cell of its chosen endpoint. -/
theorem coefficient_support_pos (c : LBond S) (hj : c.scale ≠ 0) {i : Fin 4} {x : Fine}
    (hx : coefficient S c i x ≠ 0) :
    i = c.1.2.2 ∧ S.ef x ∈ S.Δy (c.scale, center S c) ∧
      S.ef (x + unit _ i) ∈ S.Δy (c.scale, center S c) := by
  classical
  let y := cr c.scale (crd S 0 (center S c))
  have hprofile : BumpField.phiR (rj S c.scale) (Kj S c.scale) c.1.2.2
      (fromTerminal S c) y i (trinv (S := S) c.scale x) ≠ 0 := by
    simpa only [coefficient, ite_eq_right hj, y] using hx
  obtain ⟨hi, hx₀, hx₁⟩ := BumpField.bump_support (rj S c.scale) (Kj S c.scale)
    (fromTerminal S c) y hprofile
  have hcell {z : Fine} (hz : trinv (S := S) c.scale z ∈
      BumpField.Delta (rj S c.scale) (Kj S c.scale) y) :
      S.ef z ∈ S.Δy (c.scale, center S c) := by
    have hb := bump_block_fine S (j := c.scale) c.property.1 y hz
    have hcenter : tr (S := S) c.scale (MomentumTorus.emb (rj S c.scale) (Kj S c.scale) y) =
        crd S 0 (center S c) := tr_emb_cr S c.property.1 (center_fine_inLat S c)
    rw [hcenter] at hb
    have hh := (mem_Blk_iff S c.property.1 (center_fine_inLat S c) z).mp hb
    rwa [ef_crd0 S (T_zero_of_mem S (center_mem_lattice S c))] at hh
  refine ⟨hi, hcell hx₀, hcell ?_⟩
  rw [trinv_add_unit S (j := c.scale) c.property.1 x i, hi]
  exact hx₁

/-- A bump at a retained layer bond vanishes on exterior fine bonds of the
Dirichlet domain. The latter is given by pullback from the domain on the torus. -/
theorem coefficient_zero_outside (ΩD : Set (Tor (ellT S.L S.mT)))
    (hD : S.Ω 1 ⊆ ΩD) (c : LBond S) (hc : c ∈ retainedLayerBonds S ΩD)
    (i : Fin 4) (x : Fine) (hx : x ∉ SequenceOperators.bondsOf (S.ef ⁻¹' ΩD) i) :
    coefficient S c i x = 0 := by
  classical
  by_contra hn
  apply hx
  by_cases hj : c.scale = 0
  · have hn' : i = c.1.2.2 ∧ x = crd S 0 c.1.2.1 := by
      by_contra h
      exact hn (by simp [coefficient, hj, h])
    rcases hn' with ⟨rfl, rfl⟩
    have he : S.ef (crd S 0 c.1.2.1) = c.1.2.1 :=
      ef_crd0 S (T_zero_of_mem S c.property.2.1)
    change S.ef (crd S 0 c.1.2.1) ∈ ΩD ∧ S.ef (crd S 0 c.1.2.1 + unit _ c.1.2.2) ∈ ΩD
    rw [ef_add_unit, he, ← hj]
    exact hc
  · obtain ⟨_, hx₀, hx₁⟩ := coefficient_support_pos S c hj hn
    have hsub : S.Δy (c.scale, center S c) ⊆ ΩD := by
      intro z hz
      apply hD (S.Ω_anti (show 1 ≤ c.scale by omega) ?_)
      exact S.Δ_subset_Ω c.property.1 (center_mem_lattice S c) (center_mem_layer S c)
        ((S.mem_Δy.mp hz).1)
    exact ⟨hsub hx₀, hsub hx₁⟩

private lemma center_mem_detSet (c : LBond S) : (c.scale, center S c) ∈ S.detSet := by
  classical
  refine ⟨c.property.1, ⟨center_mem_layer S c, center_mem_lattice S c⟩, ?_⟩
  change center S c ∉ S.Ω (c.scale + 1)
  unfold center
  split_ifs
  · exact c.property.2.2.2.1
  · rw [bend_eq_step]
    exact c.property.2.2.2.2

lemma coefficient_center_block (c : LBond S) {i : Fin 4} {x : Fine}
    (hx : coefficient S c i x ≠ 0) :
    i = c.1.2.2 ∧ S.ef x ∈ S.Δy (c.scale, center S c) := by
  classical
  by_cases hj : c.scale = 0
  · have hn : i = c.1.2.2 ∧ x = crd S 0 c.1.2.1 := by
      by_contra h
      exact hx (by simp [coefficient, hj, h])
    refine ⟨hn.1, S.mem_Δy.mpr ⟨?_, S.ef_mem_TL0 x⟩⟩
    have hstart : c.1.2.1 ∈ S.Ω c.scale := by rw [hj, S.Ω_zero]; trivial
    have hc : center S c = c.1.2.1 := by simp [center, hstart]
    rw [hn.2, ef_crd0 S (T_zero_of_mem S c.property.2.1), hc]
    exact Metric.mem_closedBall_self (by have := sp_pos (k := S.k) S.Lpos c.scale; positivity)
  · exact ⟨(coefficient_support_pos S c hj hx).1, (coefficient_support_pos S c hj hx).2.1⟩

private lemma eq_of_center_direction_side {c d : LBond S}
    (hp : (c.scale, center S c) = (d.scale, center S d))
    (hi : c.1.2.2 = d.1.2.2) (hs : fromTerminal S c = fromTerminal S d) : c = d := by
  classical
  have hj : c.scale = d.scale := congrArg (fun p : ℕ × Tor (ellT S.L S.mT) => p.1) hp
  have hc : center S c = center S d := congrArg Prod.snd hp
  have hpos : c.1.2.1 = d.1.2.1 := by
    by_cases ha : c.1.2.1 ∈ S.Ω c.scale
    · have hb : d.1.2.1 ∈ S.Ω d.scale := by
        by_contra h
        simp [fromTerminal, ha, h] at hs
      simpa [center, ha, hb] using hc
    · have hb : d.1.2.1 ∉ S.Ω d.scale := by
        intro h
        simp [fromTerminal, ha, h] at hs
      have hterminal : S.bend c.scale c.1.2.1 c.1.2.2 =
          S.bend d.scale d.1.2.1 d.1.2.2 := by simpa [center, ha, hb] using hc
      rw [bend_eq_step, bend_eq_step, hj, hi] at hterminal
      exact add_right_cancel hterminal
  apply Subtype.ext
  exact Prod.ext hj (Prod.ext hpos hi)

/-- The layer bumps that contribute at a fixed fine bond. -/
noncomputable def contributingBumps (i : Fin 4) (x : Fine) : Finset (LBond S) := by
  classical
  exact Finset.univ.filter fun c => coefficient S c i x ≠ 0

@[simp] theorem mem_contributingBumps {i : Fin 4} {x : Fine} {c : LBond S} :
    c ∈ contributingBumps S i x ↔ coefficient S c i x ≠ 0 := by
  classical
  simp [contributingBumps]

/-- No fine bond receives contributions from more than two layer bumps. Its
site lies in a unique determining cell, and a layer bond of its direction can
have that cell's centre as either its initial or terminal endpoint. -/
theorem coefficient_count (i : Fin 4) (x : Fine) :
    (contributingBumps S i x).card ≤ 2 := by
  classical
  obtain ⟨q, _, huniq⟩ := S.blocks_partition_fine (S.ef_mem_TL0 x)
  calc
    _ ≤ (Finset.univ : Finset Bool).card := by
      apply Finset.card_le_card_of_injOn (fromTerminal S)
        (fun _ _ => Finset.mem_univ _)
      intro c hc d hd hs
      obtain ⟨hi, hx⟩ := coefficient_center_block S c (mem_contributingBumps S |>.mp hc)
      obtain ⟨hi', hx'⟩ := coefficient_center_block S d (mem_contributingBumps S |>.mp hd)
      exact eq_of_center_direction_side S
        ((huniq _ ⟨center_mem_detSet S c, hx⟩).trans (huniq _ ⟨center_mem_detSet S d, hx'⟩).symm)
        (hi.symm.trans hi') hs
    _ = 2 := by decide

open scoped Classical in
/-- At most four coefficients can enter a first difference of a field value. -/
theorem difference_coefficient_count (i κ : Fin 4) (x : Fine) :
    (contributingBumps S i x ∪ contributingBumps S i (x + unit _ κ)).card ≤ 4 := by
  refine (Finset.card_union_le _ _).trans ?_
  have h₀ := coefficient_count S i x
  have h₁ := coefficient_count S i (x + unit _ κ)
  omega

/-! ### The paths of the transported bump field -/

noncomputable def displacement (c : LBond S) (x : Fine) (i : Fin 4) : ℤ :=
  (crd S 0 c.1.2.1 i - x i).valMinAbs

/-- The path from the initial site of the fine bond to the initial site of the
layer bond, changing coordinates in the order `3, 2, 1, 0`. -/
noncomputable def transportPath (c : LBond S) (x : Fine) :
    List (Bond (SequenceAverages.N0 S)) :=
  LatticePaths.stair x (displacement S c x) [3, 2, 1, 0] 0

theorem transportPath_endpoints (c : LBond S) (x : Fine) :
    LatticePaths.Chain x (transportPath S c x) ∧
      LatticePaths.endpt x (transportPath S c x) = crd S 0 c.1.2.1 := by
  have h := LatticePaths.chain_endpt_stair x (displacement S c x) [3, 2, 1, 0] 0
  have hoff : LatticePaths.offs (displacement S c x) [3, 2, 1, 0] =
      displacement S c x := by
    funext i
    fin_cases i <;> simp [LatticePaths.offs]
  simp only [LatticePaths.ofs_zero, hoff, zero_add] at h
  refine ⟨h.1, h.2.trans ?_⟩
  funext i
  simp only [LatticePaths.ofs, Pi.add_apply, displacement, ZMod.coe_valMinAbs]
  abel

theorem transportPath_length (c : LBond S) (x : Fine) :
    (transportPath S c x).length = Blocks.d1 (crd S 0 c.1.2.1) x := by
  rw [transportPath, LatticePaths.length_stair]
  simp only [Blocks.d1, Fin.sum_univ_four, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, displacement, Blocks.cd]
  omega

theorem transportPath_shortest (c : LBond S) (x : Fine) :
    Transports.IsShortest x (crd S 0 c.1.2.1) (transportPath S c x) := by
  obtain ⟨hpath, hend⟩ := transportPath_endpoints S c x
  have hp (s : Fine) (l : List (Bond (SequenceAverages.N0 S))) (hs : LatticePaths.Chain s l) :
      Transports.IsPath s l := by
    induction l generalizing s with
    | nil => trivial
    | cons b l ih => exact ⟨hs.1, ih b.plus hs.2⟩
  refine ⟨hp x _ hpath, ?_, (transportPath_length S c x).trans (Transports.d1_comm _ _)⟩
  have heq (s : Fine) (l : List (Bond (SequenceAverages.N0 S))) :
      Transports.pend s l = LatticePaths.endpt s l := by
    induction l generalizing s with
    | nil => rfl
    | cons b l ih => exact ih b.plus
  rw [heq]
  exact hend

variable {N : ℕ}

/-- The multiscale bump field of the manuscript, with the actual gauge transport
of each bump along the prescribed coordinate path. -/
noncomputable def field (U : Config N (SequenceAverages.N0 S))
    (ν : LBond S → Matrix (Fin N) (Fin N) ℂ) : Form1 N (SequenceAverages.N0 S) :=
  fun i x => ∑ c, (coefficient S c i x : ℂ) • Ad (U.hol (transportPath S c x)) (ν c)

/-- The transported multiscale bump field of retained real data is fixed by the
Dirichlet compression and takes values in the real Lie algebra. -/
theorem field_dirichlet {G : GaugeGroup N} (hG : G.LieInput)
    (ΩD : Set (Tor (ellT S.L S.mT))) (hD : S.Ω 1 ⊆ ΩD)
    (U : Config N (SequenceAverages.N0 S)) (hU : LatticeKappa.IsGField G U)
    (ν : LBond S → Matrix (Fin N) (Fin N) ℂ)
    (hν : ∀ c ∉ retainedLayerBonds S ΩD, ν c = 0) (hνR : ∀ c, ν c ∈ G.lie) :
    (∀ i x, field S U ν i x ∈ G.lie) ∧
      SequenceOperators.piF1 hG (S.ef ⁻¹' ΩD) (field S U ν) = field S U ν :=
  transported_bump_test_field S hG (S.ef ⁻¹' ΩD) ν hν hνR (coefficient S)
    (coefficient_zero_outside S ΩD hD) U hU (fun c _ x => transportPath S c x)

/-! ### The weighted test-field bound -/

lemma scale_of_cell (c : LBond S) {x : Fine}
    (hx : S.ef x ∈ S.Δy (c.scale, center S c)) : (S.toDomSeq).sc x = c.scale := by
  have h : S.ef x ∈ (S.Ω c.scale \ S.Ω (c.scale + 1)) ∩ S.TL 0 := by
    rw [S.layer_fine (j := c.scale) c.property.1]
    exact mem_iUnion₂.mpr ⟨center S c, (center_mem_detSet S c).2, hx⟩
  rw [S.sc_eq]
  apply DomainData.scale_eq (S.toContSeq).D (i := c.scale)
  · exact c.property.1
  · rw [S.D_Ω]
    exact h.1.1
  · rw [S.D_Ω]
    exact h.1.2

noncomputable def bumpSupport (c : LBond S) : Finset (Fin 4 × Fine) := by
  classical
  exact Finset.univ.filter fun b => coefficient S c b.1 b.2 ≠ 0

@[simp] lemma mem_bumpSupport {c : LBond S} {b : Fin 4 × Fine} :
    b ∈ bumpSupport S c ↔ coefficient S c b.1 b.2 ≠ 0 := by
  classical
  simp [bumpSupport]

private noncomputable def fineWeight (x : Fine) : ℝ :=
  SequenceAverages.a0 S ^ 4 / sp S.L S.k ((S.toDomSeq).sc x) ^ 2

lemma mem_centerBlock (c : LBond S) (x : Fine) :
    x ∈ SmallFieldBlocks.Blk S.toDomSeq c.scale (crd S 0 (center S c)) ↔
      S.ef x ∈ S.Δy (c.scale, center S c) := by
  have h := mem_Blk_iff S (j := c.scale) c.property.1 (center_fine_inLat S c) x
  rw [ef_crd0 S (T_zero_of_mem S (center_mem_lattice S c))] at h
  exact h

private lemma bumpSupport_subset (c : LBond S) :
    bumpSupport S c ⊆ (SmallFieldBlocks.Blk S.toDomSeq c.scale (crd S 0 (center S c))).image
      (fun x => (c.1.2.2, x)) := by
  classical
  intro b hb
  obtain ⟨hi, hx⟩ := coefficient_center_block S c ((mem_bumpSupport S).mp hb)
  exact Finset.mem_image.mpr ⟨b.2, (mem_centerBlock S c b.2).mpr hx, Prod.ext hi.symm rfl⟩

private lemma card_centerBlock (c : LBond S) :
    (SmallFieldBlocks.Blk S.toDomSeq c.scale (crd S 0 (center S c))).card =
      (S.L ^ c.scale) ^ 4 := by
  have h := SmallFieldBlocks.sum_Blk (S := S.toDomSeq) c.scale c.property.1
    (center_fine_inLat S c) (fun _ => (1 : ℕ))
  simpa [DiscretePoincare.card_box] using h

/-- The support of a bump has at most the number of fine sites in its determining cell. -/
theorem bumpSupport_card (c : LBond S) : (bumpSupport S c).card ≤ (S.L ^ c.scale) ^ 4 := by
  classical
  exact (Finset.card_le_card (bumpSupport_subset S c)).trans
    ((Finset.card_image_le).trans (card_centerBlock S c).le)

private lemma bump_weight (c : LBond S) :
    ∑ b ∈ bumpSupport S c, fineWeight S b.2 ≤ c.ac ^ 2 := by
  classical
  let y := crd S 0 (center S c)
  let B := SmallFieldBlocks.Blk S.toDomSeq c.scale y
  let ib := fun x : Fine => (c.1.2.2, x)
  have hcell (x : Fine) :
      x ∈ B ↔ S.ef x ∈ S.Δy (c.scale, center S c) := mem_centerBlock S c x
  have hsub : bumpSupport S c ⊆ B.image ib := bumpSupport_subset S c
  have hcard : B.card = (S.L ^ c.scale) ^ 4 := card_centerBlock S c
  have heq : c.ac = (S.L : ℝ) ^ c.scale * SequenceAverages.a0 S := rfl
  calc
    _ ≤ ∑ b ∈ B.image ib, fineWeight S b.2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun b _ _ => by unfold fineWeight; positivity)
    _ = ∑ x ∈ B, fineWeight S x := by
      rw [Finset.sum_image]
      exact fun _ _ _ _ h => congrArg Prod.snd h
    _ = ∑ _ ∈ B, SequenceAverages.a0 S ^ 4 / c.ac ^ 2 := by
      refine Finset.sum_congr rfl fun x hx => ?_
      unfold fineWeight
      rw [scale_of_cell S c ((hcell x).mp hx)]
      rfl
    _ = c.ac ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul, hcard]
      push_cast
      rw [heq]
      have ha := (SequenceAverages.a0_pos S).ne'
      have hL : (S.L : ℝ) ≠ 0 := by exact_mod_cast S.Lpos.ne'
      field_simp

open scoped Matrix.Norms.L2Operator in
/-- The first estimate of the manuscript's `cor:test-field`, on the actual
multiscale transported bump field with `C_φ = 1280`. -/
theorem field_weighted_bound [NeZero N] {G : GaugeGroup N}
    (U : Config N (SequenceAverages.N0 S)) (hU : LatticeKappa.IsGField G U)
    (ν : LBond S → Matrix (Fin N) (Fin N) ℂ) :
    (∑ i : Fin 4, ∑ x : Fine,
      (SequenceAverages.a0 S ^ 4 / sp S.L S.k ((S.toDomSeq).sc x) ^ 2) *
        hs2 (field S U ν i x)) ≤ 2 * (1280 : ℝ) ^ 2 * ∑ c, c.ac ^ 2 * hs2 (ν c) := by
  classical
  let F (b : Fin 4 × Fine) := hs (field S U ν b.1 b.2)
  let w (b : Fin 4 × Fine) := fineWeight S b.2
  have hF (b : Fin 4 × Fine) :
      |F b| ≤ 1280 * ∑ c ∈ Finset.univ.filter (fun c => b ∈ bumpSupport S c), hs (ν c) := by
    have hterms (c : LBond S) :
        hs ((coefficient S c b.1 b.2 : ℂ) • Ad (U.hol (transportPath S c b.2)) (ν c)) =
          |coefficient S c b.1 b.2| * hs (ν c) := by
      rw [RegularAverages.hs_smul, Complex.norm_real, Real.norm_eq_abs,
        hs_Ad_unitary (G.unitary _ (hU.hol_mem _))]
    rw [abs_of_nonneg (hs_nonneg _)]
    calc
      _ ≤ ∑ c : LBond S, hs ((coefficient S c b.1 b.2 : ℂ) •
          Ad (U.hol (transportPath S c b.2)) (ν c)) := RegularAverages.hs_sum_le _ _
      _ = ∑ c : LBond S, |coefficient S c b.1 b.2| * hs (ν c) :=
        Finset.sum_congr rfl fun c _ => hterms c
      _ = ∑ c ∈ Finset.univ.filter (fun c => b ∈ bumpSupport S c),
          |coefficient S c b.1 b.2| * hs (ν c) := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro c _ hc
        have hc' : coefficient S c b.1 b.2 = 0 := by simpa using hc
        simp [hc']
      _ ≤ _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun c _ =>
          mul_le_mul_of_nonneg_right ((coefficient_le S c b.1 b.2).trans (by norm_num))
            (hs_nonneg _)
  have hcount (b : Fin 4 × Fine) :
      (Finset.univ.filter (fun c => b ∈ bumpSupport S c)).card ≤ 2 := by
    have ht : Finset.univ.filter (fun c => b ∈ bumpSupport S c) =
        contributingBumps S b.1 b.2 := by
      ext c
      simp
    rw [ht]
    exact coefficient_count S b.1 b.2
  have h := TestField.field_first (bumpSupport S) w LBond.ac F (fun c => hs (ν c))
    (fun b => by dsimp [w, fineWeight]; positivity) (fun _ => hs_nonneg _) hF hcount
    (bump_weight S) (by norm_num : 0 ≤ (1280 : ℝ))
  rw [Fintype.sum_prod_type] at h
  simpa only [F, w, fineWeight, hs_sq] using h

end LayerBump
end BlockFormDirichlet
end CoreLean

