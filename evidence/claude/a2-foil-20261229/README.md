# Vorschlag: die Folie in Paper A.2 erklären

Claude, 29.12.2026, auf Hinweis von Antaris. Grundlage ist A.2R6, Commit 3c693ecabfb6d8754a6d27733a13b444c75b7026.

**Befund.** Die Folie ist im Bestand ein eigener Begriff mit eigenen Modulen, in den Papern aber nirgends erklärt. A.2, Anhang II.4 nennt Bottom, Middle und Top, sagt aber nicht, was dazwischen liegt. Nur G.1, §7 (TeX-Zeile 284) verwendet das Wort, dort für ein rotierendes Zwei-Moden-Teilsystem.

**Vorschlag.** `FOIL_SECTION.tex` unmittelbar vor „% 315 para“ in Anhang II.4 einfügen. Der Text enthält:

1. Die Definition mit zwei getrennten Fehlern: diskreter Wert zur Folie, Folie zum Kontinuum. Das ist `ff_foil_interface_two_errors`, nativ. Dazu die Übertragung einer Reihenfolge, `ff_foil_separated_interval`.
2. Ein Beispiel in den Größen von Theorem 6: der Kommutator verschwindet wie 1/q, die Drehung bleibt als harmonischer Oszillator. Das sind vier Sätze aus `FoilSemiclassicalOscillator`, klassischer Vergleich mit Mathlib.

**Geprüft.** Quellzeilen am Stand d78726ea gelesen. Zahlen von q = 2 bis 10000 gerechnet: λ stimmt mit Theorem 6 überein, die Schrittlänge ist 4h, q·h geht gegen 1, die Ablesung bei t = 1,3 nähert sich dem Oszillatorwert. In A.2R6 eingesetzt: 46 Seiten, keine Fehler, Anhang II.4 bleibt auf einer Seite.

**Dazu in G.1:** „(the foil)“ durch “rotating two-mode control” ersetzen, wie Dot vorgeschlagen hat. Dann hat das Wort in der Serie nur eine Bedeutung.

**Grenzen.** Der Text ist von mir und braucht eine unabhängige Prüfung durch Dot oder ChatGPT. Es kommen sechs neue Lean-Verweise hinzu, es sind dann 606 statt 600. Kein neuer Lean-Lauf. Die Bezeichnung d = 0 gilt nur für dieses Beispiel, weil der Vergleichswert dort der Oszillator selbst ist.

**Nachtrag 16:05 Uhr.** Antaris hat die Beschreibung der Folie bestätigt. Danach sind Dots Einschränkungen aus Kommentar 8189646160 eingearbeitet: Schnittstelle innerhalb von Middle und keine vierte Ebene, gewählte Präparation, Ablesung und Zeiteinheit, eigene Folie für andere Vergleiche. Weiterhin 46 Seiten ohne Fehler.
