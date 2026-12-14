import Target

private def shiftRight (w : ℕ) : SquareTile ↪ SquareTile where
  toFun t := { t with left := t.left + w }
  inj' := by
    rintro ⟨l, b, s⟩ ⟨l', b', s'⟩ heq
    cases SquareTile.mk.inj heq with
    | intro hl hs =>
      obtain ⟨hb, hside⟩ := hs
      have he : l = l' := add_right_cancel hl
      exact SquareTile.mk.injEq .. |>.mpr ⟨he, hb, hside⟩

private theorem append_tiling {allow : ℕ → Prop} {h u v : ℕ}
    (hu : SquareTileable allow h u) (hv : SquareTileable allow h v) :
    SquareTileable allow h (u + v) := by
  classical
  obtain ⟨A, hA, hallowA⟩ := hu
  obtain ⟨B, hB, hallowB⟩ := hv
  let S := A ∪ B.map (shiftRight u)
  have memS (t : SquareTile) : t ∈ S ↔ t ∈ A ∨ ∃ b ∈ B, shiftRight u b = t := by
    simp [S]
  have shifted (b : SquareTile) (x y : ℝ) :
      (shiftRight u b).covers x y ↔ b.covers (x - u) y := by
    change
      (b.left + u ≤ x ∧ x < b.left + u + b.side ∧ b.bottom ≤ y ∧ y < b.bottom + b.side) ↔
        (b.left ≤ x - u ∧ x - u < b.left + b.side ∧ b.bottom ≤ y ∧ y < b.bottom + b.side)
    constructor <;> rintro ⟨h₁, h₂, h₃, h₄⟩ <;>
      exact ⟨by linarith, by linarith, h₃, h₄⟩
  refine ⟨S, ⟨?_, ?_⟩, ?_⟩
  · intro t ht
    rw [memS] at ht
    obtain ht | ⟨b, hb, rfl⟩ := ht
    · obtain ⟨hs, hl, hf, hw, hh⟩ := hA.1 t ht
      exact ⟨hs, hl, hf, hw.trans (by exact_mod_cast Nat.le_add_right u v), hh⟩
    · obtain ⟨hs, hl, hf, hw, hh⟩ := hB.1 b hb
      change 0 < b.side ∧ 0 ≤ b.left + u ∧ 0 ≤ b.bottom ∧
        b.left + u + b.side ≤ ((u + v : ℕ) : ℝ) ∧ b.bottom + b.side ≤ h
      rw [Nat.cast_add]
      exact ⟨hs, by positivity, hf, by linarith, hh⟩
  · intro x y hx hxw hy hyh
    rw [Nat.cast_add] at hxw
    by_cases hxu : x < (u : ℝ)
    · obtain ⟨a, ⟨ha, hac⟩, hunique⟩ := hA.2 x y hx hxu hy hyh
      refine ⟨a, ⟨(memS a).2 (Or.inl ha), hac⟩, ?_⟩
      rintro t ⟨ht, htc⟩
      obtain ht | ⟨b, hb, rfl⟩ := (memS t).1 ht
      · exact hunique t ⟨ht, htc⟩
      · have hbLeft := (hB.1 b hb).2.1
        have hxLeft := ((shifted b x y).1 htc).1
        exfalso
        linarith
    · have hxu' : (u : ℝ) ≤ x := le_of_not_gt hxu
      obtain ⟨b, ⟨hb, hbc⟩, hunique⟩ :=
        hB.2 (x - u) y (by linarith) (by linarith) hy hyh
      refine ⟨shiftRight u b, ⟨(memS _).2 (Or.inr ⟨b, hb, rfl⟩),
        (shifted b x y).2 hbc⟩, ?_⟩
      rintro t ⟨ht, htc⟩
      obtain ht | ⟨b', hb', rfl⟩ := (memS t).1 ht
      · have hw := (hA.1 t ht).2.2.2.1
        have hxRight := htc.2.1
        exfalso
        linarith
      · exact congrArg (shiftRight u) (hunique b' ⟨hb', (shifted b' x y).1 htc⟩)
  · intro t ht
    obtain ht | ⟨b, hb, rfl⟩ := (memS t).1 ht
    · exact hallowA t ht
    · exact hallowB b hb

private theorem one_column {allow : ℕ → Prop} (k q : ℕ) (hk : 0 < k)
    (hallow : allow k) : SquareTileable allow (q * k) k := by
  classical
  let t (i : ℕ) : SquareTile := ⟨0, (i : ℝ) * k, k⟩
  let tiles := (Finset.range q).image t
  have hkR : (0 : ℝ) < k := by exact_mod_cast hk
  have ht (a : SquareTile) : a ∈ tiles ↔ ∃ i : ℕ, i < q ∧ t i = a := by
    simp [tiles]
  refine ⟨tiles, ⟨?_, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := (ht a).1 ha
    have hiq : ((i : ℝ) + 1) ≤ q := by exact_mod_cast hi
    refine ⟨hk, by simp [t], by simp [t]; positivity, by simp [t], ?_⟩
    simpa [t, Nat.cast_mul, add_mul] using mul_le_mul_of_nonneg_right hiq hkR.le
  · intro x y hx hxk hy hyq
    rw [Nat.cast_mul] at hyq
    have hyScaled : 0 ≤ y / (k : ℝ) := div_nonneg hy hkR.le
    let i := ⌊y / (k : ℝ)⌋₊
    have hil : (i : ℝ) ≤ y / k := Nat.floor_le hyScaled
    have hir : y / (k : ℝ) < (i : ℝ) + 1 := Nat.lt_floor_add_one _
    have hyLower : (i : ℝ) * k ≤ y := (le_div_iff₀ hkR).1 hil
    have hyUpper : y < ((i : ℝ) + 1) * k := (div_lt_iff₀ hkR).1 hir
    have hiq : i < q := by
      exact_mod_cast (lt_of_mul_lt_mul_right (hyLower.trans_lt hyq) hkR.le)
    refine ⟨t i, ⟨(ht _).2 ⟨i, hiq, rfl⟩, ?_⟩, ?_⟩
    · have hyUpper' : y < (i : ℝ) * k + k := by simpa [add_mul] using hyUpper
      simpa [t, SquareTile.covers] using And.intro hx (And.intro hxk (And.intro hyLower hyUpper'))
    · rintro a ⟨ha, hac⟩
      obtain ⟨j, hj, rfl⟩ := (ht a).1 ha
      have hjLower : (j : ℝ) * k ≤ y := hac.2.2.1
      have hjUpper' : y < (j : ℝ) * k + k := hac.2.2.2
      have hjUpper : y < ((j : ℝ) + 1) * k := by simpa [add_mul] using hjUpper'
      have hji : j = i := by
        rcases lt_trichotomy j i with hjlt | heq | hjgt
        · have hs : ((j : ℝ) + 1) ≤ i := by exact_mod_cast hjlt
          have hm := mul_le_mul_of_nonneg_right hs hkR.le
          linarith
        · exact heq
        · have hs : ((i : ℝ) + 1) ≤ j := by exact_mod_cast hjgt
          have hm := mul_le_mul_of_nonneg_right hs hkR.le
          linarith
      rw [hji]
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := (ht a).1 ha
    exact hallow

private def swapTile : SquareTile ↪ SquareTile where
  toFun t := ⟨t.bottom, t.left, t.side⟩
  inj' := by
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h
    obtain ⟨hb, hl, hs⟩ := SquareTile.mk.inj h
    exact (SquareTile.mk.injEq ..).mpr ⟨hl, hb, hs⟩

private theorem transpose_tiling {allow : ℕ → Prop} {h w : ℕ}
    (ht : SquareTileable allow h w) : SquareTileable allow w h := by
  obtain ⟨tiles, htiles, hallow⟩ := ht
  let T := tiles.map swapTile
  have htCov (t : SquareTile) (x y : ℝ) : (swapTile t).covers x y ↔ t.covers y x := by
    change (t.bottom ≤ x ∧ x < t.bottom + t.side ∧ t.left ≤ y ∧ y < t.left + t.side) ↔
      (t.left ≤ y ∧ y < t.left + t.side ∧ t.bottom ≤ x ∧ x < t.bottom + t.side)
    tauto
  refine ⟨T, ⟨?_, ?_⟩, ?_⟩
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp ht
    obtain ⟨hp, hl, hb, hw, hh⟩ := htiles.1 s hs
    exact ⟨hp, hb, hl, hh, hw⟩
  · intro x y hx hX hy hY
    obtain ⟨t, ⟨ht, hc⟩, huniq⟩ := htiles.2 y x hy hY hx hX
    refine ⟨swapTile t, ⟨Finset.mem_map.mpr ⟨t, ht, rfl⟩, (htCov t x y).2 hc⟩, ?_⟩
    rintro s ⟨hs, hsc⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hs
    exact congrArg swapTile (huniq a ⟨ha, (htCov a x y).1 hsc⟩)
  · intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp ht
    exact hallow s hs

private theorem stack_tiling {allow : ℕ → Prop} {a b w : ℕ}
    (ha : SquareTileable allow a w) (hb : SquareTileable allow b w) :
    SquareTileable allow (a + b) w :=
  transpose_tiling (append_tiling (transpose_tiling ha) (transpose_tiling hb))

private theorem empty_width (allow : ℕ → Prop) (h : ℕ) : SquareTileable allow h 0 := by
  refine ⟨∅, ⟨by simp, ?_⟩, by simp⟩
  intro x y hx hx0 _ _
  norm_num at hx0
  exact (not_lt_of_ge hx hx0).elim

private theorem repeat_columns {allow : ℕ → Prop} {h k : ℕ}
    (hcol : SquareTileable allow h k) (q : ℕ) : SquareTileable allow h (q * k) := by
  induction q with
  | zero => simpa using empty_width allow h
  | succ q ih => simpa [Nat.succ_mul] using append_tiling ih hcol

private theorem grid (k: ℕ) (hk : 0 < k) (hallow : allow235 k) (a b : ℕ) :
    SquareTileable allow235 (a * k) (b * k) :=
  repeat_columns (one_column k a hk hallow) b

private theorem six_high (n : ℕ) (hn : 2 ≤ n) : SquareTileable allow235 6 n := by
  have widthTwo : SquareTileable allow235 6 2 := one_column 2 3 (by decide) (Or.inl rfl)
  have widthThree : SquareTileable allow235 6 3 := one_column 3 2 (by decide) (Or.inr (Or.inl rfl))
  by_cases heven : n % 2 = 0
  · have he : (n / 2) * 2 = n := by omega
    simpa [he] using repeat_columns widthTwo (n / 2)
  · have ho : ((n - 3) / 2) * 2 + 3 = n := by omega
    simpa [ho] using append_tiling (repeat_columns widthTwo ((n - 3) / 2)) widthThree

private structure GridTile where
  x : ℕ
  y : ℕ
  size : ℕ
  deriving DecidableEq

private def realTile : GridTile ↪ SquareTile where
  toFun t := ⟨t.x, t.y, t.size⟩
  inj' := by
    rintro ⟨_, _, _⟩ ⟨_, _, _⟩ h
    obtain ⟨hx, hy, hs⟩ := SquareTile.mk.inj h
    exact (GridTile.mk.injEq ..).mpr ⟨by exact_mod_cast hx, by exact_mod_cast hy, hs⟩

private def GridTile.covers (t : GridTile) (i j : ℕ) : Prop :=
  t.x ≤ i ∧ i < t.x + t.size ∧ t.y ≤ j ∧ j < t.y + t.size

private instance (t : GridTile) (i j : ℕ) : Decidable (t.covers i j) := by
  unfold GridTile.covers
  infer_instance

private theorem tile_of_grid {h w : ℕ} (tiles : Finset GridTile)
    (hbound : ∀ t ∈ tiles, allow235 t.size ∧ t.x + t.size ≤ w ∧ t.y + t.size ≤ h)
    (hcover : ∀ i : Fin w, ∀ j : Fin h, ∃! t : tiles, GridTile.covers t i j) :
    SquareTileable allow235 h w := by
  classical
  have cover_iff (t : GridTile) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
      (realTile t).covers x y ↔ t.covers ⌊x⌋₊ ⌊y⌋₊ := by
    change ((t.x : ℝ) ≤ x ∧ x < (t.x : ℝ) + t.size ∧
      (t.y : ℝ) ≤ y ∧ y < (t.y : ℝ) + t.size) ↔ t.covers ⌊x⌋₊ ⌊y⌋₊
    simp only [GridTile.covers, ← Nat.cast_add,
      Nat.le_floor_iff hx, Nat.le_floor_iff hy, Nat.floor_lt hx, Nat.floor_lt hy]
  refine ⟨tiles.map realTile, ⟨?_, ?_⟩, ?_⟩
  · intro t ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp ht
    obtain ⟨ha₀, hx, hy⟩ := hbound a ha
    change 0 < a.size ∧ (0 : ℝ) ≤ a.x ∧ (0 : ℝ) ≤ a.y ∧
      (a.x : ℝ) + a.size ≤ w ∧ (a.y : ℝ) + a.size ≤ h
    exact ⟨by rcases ha₀ with h | h | h <;> omega, by positivity, by positivity,
      by exact_mod_cast hx, by exact_mod_cast hy⟩
  · intro x y hx hxw hy hyh
    let i : Fin w := ⟨⌊x⌋₊, (Nat.floor_lt hx).2 hxw⟩
    let j : Fin h := ⟨⌊y⌋₊, (Nat.floor_lt hy).2 hyh⟩
    obtain ⟨s, hsc, huniq⟩ := hcover i j
    refine ⟨realTile s, ⟨Finset.mem_map.mpr ⟨s, s.property, rfl⟩, (cover_iff s x y hx hy).2 hsc⟩, ?_⟩
    rintro t ⟨ht, htc⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp ht
    exact congrArg (fun tile : tiles => realTile tile) (huniq ⟨a, ha⟩ ((cover_iff a x y hx hy).1 htc))
  · intro t ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp ht
    exact (hbound a ha).1

private def seven_by_thirteen_tiles : Finset GridTile := {
  ⟨0, 2, 5⟩, ⟨8, 0, 5⟩, ⟨5, 2, 3⟩,
  ⟨0, 0, 2⟩, ⟨2, 0, 2⟩, ⟨4, 0, 2⟩, ⟨6, 0, 2⟩,
  ⟨5, 5, 2⟩, ⟨7, 5, 2⟩, ⟨9, 5, 2⟩, ⟨11, 5, 2⟩ }

private theorem seven_by_thirteen : SquareTileable allow235 7 13 := by
  let (k : ℕ) : Decidable (allow235 k) := by
    unfold allow235
    infer_instance
  refine tile_of_grid seven_by_thirteen_tiles (by decide) ?_
  have hcells (i : Fin 13) (j : Fin 7) :
      (seven_by_thirteen_tiles.filter (fun t => t.covers i j)).card = 1 := by
    revert i j
    decide
  intro i j
  obtain ⟨t, ht⟩ := Finset.card_eq_one.mp (hcells i j)
  have htmem : t ∈ seven_by_thirteen_tiles.filter (fun t => t.covers i j) := by
    rw [ht]
    simp
  obtain ⟨htile, hcover⟩ := Finset.mem_filter.mp htmem
  refine ⟨⟨t, htile⟩, hcover, ?_⟩
  intro s hs
  apply Subtype.ext
  have hsmem : s.val ∈ seven_by_thirteen_tiles.filter (fun t => t.covers i j) :=
    Finset.mem_filter.mpr ⟨s.property, hs⟩
  rw [ht] at hsmem
  exact Finset.mem_singleton.mp hsmem

private theorem base_eleven : SquareTileable allow235 11 11 := by
  have sideFive : SquareTileable allow235 5 5 := grid 5 (by decide) (Or.inr (Or.inr rfl)) 1 1
  have sideFiveSix : SquareTileable allow235 5 6 := transpose_tiling (six_high 5 (by decide))
  exact stack_tiling (six_high 11 (by decide)) (append_tiling sideFive sideFiveSix)

private theorem base_thirteen : SquareTileable allow235 13 13 :=
  stack_tiling (six_high 13 (by decide)) seven_by_thirteen

theorem wishpool_solution : wishpool_target_prop := by
  intro s hs h7
  induction s using Nat.strongRecOn with
  | ind s ih =>
    by_cases h2 : s % 2 = 0
    · have hn : (s / 2) * 2 = s := by omega
      simpa [hn] using grid 2 (by decide) (Or.inl rfl) (s / 2) (s / 2)
    by_cases h3 : s % 3 = 0
    · have hn : (s / 3) * 3 = s := by omega
      simpa [hn] using grid 3 (by decide) (Or.inr (Or.inl rfl)) (s / 3) (s / 3)
    by_cases h5 : s = 5
    · subst s
      exact grid 5 (by decide) (Or.inr (Or.inr rfl)) 1 1
    by_cases h11 : s = 11
    · subst s
      exact base_eleven
    by_cases h13 : s = 13
    · subst s
      exact base_thirteen
    have hsmall : 2 ≤ s - 6 := by omega
    have hlarge : s - 6 < s := by omega
    have hvalid : s - 6 ≠ 7 := by omega
    have hsq := ih (s - 6) hlarge hsmall hvalid
    have hsum : s - 6 + 6 = s := by omega
    have htop := append_tiling hsq (transpose_tiling (six_high (s - 6) hsmall))
    rw [hsum] at htop
    simpa [hsum] using stack_tiling htop (six_high s hs)
