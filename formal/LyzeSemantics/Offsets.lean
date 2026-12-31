namespace LyzeSemantics.Offsets

structure HtmlSlice where
  base : Nat
  len : Nat
  htmlLen : Nat
  valid : base + len ≤ htmlLen

def HtmlSlice.toHost (s : HtmlSlice) (localOff : Nat) : Nat :=
  s.base + localOff

def HtmlSlice.toLocal (s : HtmlSlice) (hostOff : Nat) : Nat :=
  hostOff - s.base

theorem toLocal_toHost (s : HtmlSlice) (localOff : Nat) :
    s.toLocal (s.toHost localOff) = localOff := by
  simp [HtmlSlice.toLocal, HtmlSlice.toHost]

theorem toHost_toLocal (s : HtmlSlice) (hostOff : Nat) (h : s.base ≤ hostOff) :
    s.toHost (s.toLocal hostOff) = hostOff := by
  simp [HtmlSlice.toLocal, HtmlSlice.toHost]
  omega

theorem toHost_span_bounds (s : HtmlSlice) (lo hi : Nat)
    (h1 : lo ≤ hi) (h2 : hi ≤ s.len) :
    s.base ≤ s.toHost lo ∧ s.toHost lo ≤ s.toHost hi ∧ s.toHost hi ≤ s.htmlLen := by
  have hv := s.valid
  simp [HtmlSlice.toHost]
  omega

theorem toHost_mono (s : HtmlSlice) (a b : Nat) (h : a ≤ b) :
    s.toHost a ≤ s.toHost b := by
  simp [HtmlSlice.toHost]
  omega

theorem toHost_injective (s : HtmlSlice) (a b : Nat)
    (h : s.toHost a = s.toHost b) : a = b := by
  simp [HtmlSlice.toHost] at h
  omega

inductive CharWidth where
  | bmp1
  | bmp2
  | bmp3
  | astral
  deriving DecidableEq, Repr

def CharWidth.utf8Bytes : CharWidth → Nat
  | .bmp1 => 1
  | .bmp2 => 2
  | .bmp3 => 3
  | .astral => 4

def CharWidth.utf16Units : CharWidth → Nat
  | .bmp1 | .bmp2 | .bmp3 => 1
  | .astral => 2

def utf8Len : List CharWidth → Nat
  | [] => 0
  | c :: cs => c.utf8Bytes + utf8Len cs

def utf16Len : List CharWidth → Nat
  | [] => 0
  | c :: cs => c.utf16Units + utf16Len cs

def utf8ToUtf16 (cs : List CharWidth) (target : Nat) : Nat :=
  match cs with
  | [] => 0
  | c :: rest =>
    if target < c.utf8Bytes then 0
    else c.utf16Units + utf8ToUtf16 rest (target - c.utf8Bytes)

def utf16ToUtf8 (cs : List CharWidth) (target : Nat) : Nat :=
  match cs with
  | [] => 0
  | c :: rest =>
    if target < c.utf16Units then 0
    else c.utf8Bytes + utf16ToUtf8 rest (target - c.utf16Units)

theorem char_roundtrip_utf16 (cs : List CharWidth) :
    utf16ToUtf8 cs (utf16Len cs) = utf8Len cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    have hpos : 0 < c.utf16Units := by cases c <;> decide
    simp [utf16Len, utf8Len, utf16ToUtf8, ih]
    omega

theorem char_roundtrip_utf8 (cs : List CharWidth) :
    utf8ToUtf16 cs (utf8Len cs) = utf16Len cs := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
    have hpos : 0 < c.utf8Bytes := by cases c <;> decide
    simp [utf16Len, utf8Len, utf8ToUtf16, ih]
    omega

theorem prefix_utf8_to_utf16_roundtrip (p s : List CharWidth) :
    utf8ToUtf16 (p ++ s) (utf8Len p) = utf16Len p ∧
    utf16ToUtf8 (p ++ s) (utf16Len p) = utf8Len p := by
  induction p with
  | nil =>
    cases s with
    | nil => simp [utf8Len, utf16Len, utf8ToUtf16, utf16ToUtf8]
    | cons c rest =>
      have h8 : 0 < c.utf8Bytes := by cases c <;> decide
      have h16 : 0 < c.utf16Units := by cases c <;> decide
      simp [utf8Len, utf16Len, utf8ToUtf16, utf16ToUtf8, h8, h16]
  | cons c rest ih =>
    have h8 : ¬ (c.utf8Bytes + utf8Len rest < c.utf8Bytes) := by omega
    have h16 : ¬ (c.utf16Units + utf16Len rest < c.utf16Units) := by omega
    simp [List.cons_append, utf8Len, utf16Len, utf8ToUtf16, utf16ToUtf8, h8, h16, ih.1, ih.2]

theorem utf8_to_utf16_mono (cs : List CharWidth) (a b : Nat) (h : a ≤ b) :
    utf8ToUtf16 cs a ≤ utf8ToUtf16 cs b := by
  induction cs generalizing a b with
  | nil => simp [utf8ToUtf16]
  | cons c rest ih =>
    simp only [utf8ToUtf16]
    split
    · omega
    · split
      · omega
      · have hsub : a - c.utf8Bytes ≤ b - c.utf8Bytes := by omega
        have := ih (a - c.utf8Bytes) (b - c.utf8Bytes) hsub
        omega

theorem utf16_to_utf8_mono (cs : List CharWidth) (a b : Nat) (h : a ≤ b) :
    utf16ToUtf8 cs a ≤ utf16ToUtf8 cs b := by
  induction cs generalizing a b with
  | nil => simp [utf16ToUtf8]
  | cons c rest ih =>
    simp only [utf16ToUtf8]
    split
    · omega
    · split
      · omega
      · have hsub : a - c.utf16Units ≤ b - c.utf16Units := by omega
        have := ih (a - c.utf16Units) (b - c.utf16Units) hsub
        omega

end LyzeSemantics.Offsets
