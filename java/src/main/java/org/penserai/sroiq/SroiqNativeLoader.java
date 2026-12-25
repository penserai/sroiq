package org.penserai.sroiq;

import java.io.IOException;
import java.io.InputStream;
import java.nio.file.Files;
import java.nio.file.Path;
import java.nio.file.StandardCopyOption;
import java.util.Locale;
import java.util.concurrent.atomic.AtomicBoolean;

/**
 * Loads the native {@code sroiq_jni} shared library once per JVM.
 *
 * <p>Resolution order:
 * <ol>
 *   <li>JVM system property {@code -Dsroiq.jni.path=/path/to/libsroiq_jni.{so,dylib,dll}}</li>
 *   <li>Environment variable {@code SROIQ_JNI_PATH}</li>
 *   <li>Bundled classpath resource {@code /native/<os>-<arch>/<mapped-lib-name>}</li>
 *   <li>Standard {@link System#loadLibrary(String) System.loadLibrary("sroiq_jni")} via {@code java.library.path}</li>
 * </ol>
 */
final class SroiqNativeLoader {
    private static final String LIB_NAME = "sroiq_jni";
    private static final AtomicBoolean LOADED = new AtomicBoolean(false);

    private SroiqNativeLoader() {}

    static void ensureLoaded() {
        if (LOADED.get()) {
            return;
        }
        synchronized (SroiqNativeLoader.class) {
            if (LOADED.get()) {
                return;
            }
            if (tryLoadExplicitPath(System.getProperty("sroiq.jni.path"))
                    || tryLoadExplicitPath(System.getenv("SROIQ_JNI_PATH"))
                    || tryLoadFromClasspath()) {
                LOADED.set(true);
                return;
            }
            System.loadLibrary(LIB_NAME);
            LOADED.set(true);
        }
    }

    private static boolean tryLoadExplicitPath(String rawPath) {
        if (rawPath == null || rawPath.isBlank()) {
            return false;
        }
        Path p = Path.of(rawPath).toAbsolutePath();
        if (Files.isDirectory(p)) {
            p = p.resolve(System.mapLibraryName(LIB_NAME));
        }
        if (!Files.isRegularFile(p)) {
            throw new UnsatisfiedLinkError("SROIQ JNI library not found at explicit path: " + p);
        }
        System.load(p.toString());
        return true;
    }

    private static boolean tryLoadFromClasspath() {
        String resource = "/native/" + detectPlatformKey() + "/" + System.mapLibraryName(LIB_NAME);
        try (InputStream in = SroiqNativeLoader.class.getResourceAsStream(resource)) {
            if (in == null) {
                return false;
            }
            String fileName = System.mapLibraryName(LIB_NAME);
            int dot = fileName.lastIndexOf('.');
            String prefix = dot > 0 ? fileName.substring(0, dot) + "-" : "sroiq_jni-";
            String suffix = dot > 0 ? fileName.substring(dot) : ".bin";
            Path temp = Files.createTempFile(prefix, suffix);
            temp.toFile().deleteOnExit();
            Files.copy(in, temp, StandardCopyOption.REPLACE_EXISTING);
            System.load(temp.toAbsolutePath().toString());
            return true;
        } catch (IOException e) {
            throw new UnsatisfiedLinkError("Failed to extract bundled SROIQ JNI library " + resource + ": " + e.getMessage());
        }
    }

    private static String detectPlatformKey() {
        String osRaw = System.getProperty("os.name", "").toLowerCase(Locale.ROOT);
        String os;
        if (osRaw.contains("mac") || osRaw.contains("darwin")) {
            os = "macos";
        } else if (osRaw.contains("win")) {
            os = "windows";
        } else {
            os = "linux";
        }

        String archRaw = System.getProperty("os.arch", "").toLowerCase(Locale.ROOT);
        String arch;
        if (archRaw.equals("aarch64") || archRaw.equals("arm64")) {
            arch = "aarch64";
        } else if (archRaw.equals("amd64") || archRaw.equals("x86_64")) {
            arch = "x86_64";
        } else {
            arch = archRaw;
        }
        return os + "-" + arch;
    }
}
